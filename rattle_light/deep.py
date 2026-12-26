"""Deep mode (opt-in, --deep): close tier-C clauses toward Rattle.

Fast path (classify.py) is unchanged and sub-second. Deep mode
parses each clause, unfolds spec helpers whose definitions are
known (copied from components/*/specs/Lib.antt), case-splits
finite disjunctions, and linear-encodes what it can. Residue is
reported as opaque atoms, never silently dropped or weakened:

  is_ok/is_err/is_some r   tag equality (Ok/Err/Some)
  andb a b                 bool and, case split (cond a b false)
  clusterOk c              2 <= c <= 268435446
  charCount e              opaque nat, 0 <= v <= length e
                           (induction on charCount definition)
  nth xs i                 opaque nat >= 0 (get_or xs i 0)
  z_<n>/z_neg<n>           signed constants (pos n / negsuc n-1)
  IsPowerOfTwo n           n in {1,2,4,8,16,32,64,128}, case split
  x % k == r               opaque in deep mode: rational q would
                           not model integer remainder exactly

Structural predicates (ValidHeap, LookupFrom, HandleIsNode, ...)
stay opaque: deep mode records them, it does not prove them.
Results cached per component by content hash + GUID.
"""
import os, json, time, hashlib, re
from fractions import Fraction
from .kernel import lin, prove
from .parser import parse_clause, print_clause, ParseError
from .classify import extract, tier, component_hash

MAX_CASES = 32
DEEP_CACHE_VERSION = 2


class Opaque(Exception):
    pass


def _atom_name(a):
    return print_clause(a)


def expr_lin(a, domains, fresh):
    """Parser-AST expr -> (coeffs, const) or raise Opaque."""
    t = a[0]
    if t == 'num':
        return {}, Fraction(a[1])
    if t == 'atom':
        name = a[1]
        if re.fullmatch(r'specs\.z_neg[0-9]+', name):
            return {}, Fraction(-int(name[11:]))
        if re.fullmatch(r'specs\.z_[0-9]+', name):
            return {}, Fraction(int(name[8:]))
        if name.startswith('specs.z_'):
            raise Opaque(name)
        if name in ('true', 'false'):
            return {}, Fraction(1 if name == 'true' else 0)
        return {name: Fraction(1)}, Fraction(0)
    if t == 'app':
        head, args = a[1], a[2]
        h = head[1] if head[0] == 'atom' else None
        if h == 'length' and len(args) == 1:
            v = 'len:' + _atom_name(args[0])
            domains.setdefault(v, lin({v: -1}, 0))
            return {v: Fraction(1)}, Fraction(0)
        if h == 'specs.charCount' and len(args) == 1:
            v = 'charCount:' + _atom_name(args[0])
            if v not in domains:
                lc, lk = expr_lin(('app', ('atom', 'length'), args),
                                  domains, fresh)
                domains[v] = lin({v: -1}, 0)
                d = {v: Fraction(1)}
                for var, c in lc.items():
                    d[var] = d.get(var, Fraction(0)) - c
                domains[v + ':le'] = lin(d, -lk)
            return {v: Fraction(1)}, Fraction(0)
        if h == 'specs.nth' and len(args) == 2:
            v = 'nth:' + _atom_name(args[0]) + ':' + _atom_name(args[1])
            domains.setdefault(v, lin({v: -1}, 0))
            return {v: Fraction(1)}, Fraction(0)
        if h in ('pos', 'negsuc') and len(args) == 1:
            c, k = expr_lin(args[0], domains, fresh)
            if h == 'pos':
                return c, k
            return {v: -x for v, x in c.items()}, -k - 1
        raise Opaque(_atom_name(a))
    if t == 'arith':
        op, x, y = a[1], a[2], a[3]
        if op in ('+', '-'):
            cx, kx = expr_lin(x, domains, fresh)
            cy, ky = expr_lin(y, domains, fresh)
            s = 1 if op == '+' else -1
            for v, c in cy.items():
                cx[v] = cx.get(v, Fraction(0)) + s * c
            return {v: c for v, c in cx.items() if c}, kx + s * ky
        if op == '*':
            cx, kx = expr_lin(x, domains, fresh)
            cy, ky = expr_lin(y, domains, fresh)
            if not cx:
                return {v: c * kx for v, c in cy.items()}, ky * kx
            if not cy:
                return {v: c * ky for v, c in cx.items()}, kx * ky
            raise Opaque(_atom_name(a) + ' (nonlinear)')
        raise Opaque(_atom_name(a))
    raise Opaque(_atom_name(a))


def _cmp_forms(op, x, y, domains, fresh):
    # x % k == r  ->  x = k*q + r
    if op == '==' and x[0] == 'arith' and x[1] == '%' and x[3][0] == 'num':
        k = x[3][1]
        q = fresh('modq')
        lhs = ('arith', '-', x[2],
               ('arith', '+', ('arith', '*', ('num', k), ('atom', q)), y))
        return _cmp_forms('==', lhs, ('num', 0), domains, fresh)
    cx, kx = expr_lin(x, domains, fresh)
    cy, ky = expr_lin(y, domains, fresh)
    d = dict(cx)
    for v, c in cy.items():
        d[v] = d.get(v, Fraction(0)) - c
    const = kx - ky
    if op == '==':
        return [lin(d, const), lin({v: -c for v, c in d.items()}, -const)]
    if op == '!=':
        raise Opaque('!=')
    if op == '<=':
        return [lin(d, const)]
    if op == '<':
        return [lin(d, const, strict=True)]
    if op == '>=':
        return [lin({v: -c for v, c in d.items()}, -const)]
    if op == '>':
        return [lin({v: -c for v, c in d.items()}, -const, strict=True)]
    raise Opaque(op)


def _cap(cases, opaque, label):
    if len(cases) > MAX_CASES:
        return cases[:MAX_CASES], opaque + [
            f'case-truncation:{label}']
    return cases, opaque


def _and_pair(left, right, label='and'):
    cases = [x + y for x in left[0] for y in right[0]]
    return _cap(cases, left[1] + right[1], label)


def _or_pair(left, right, label='or'):
    return _cap(left[0] + right[0], left[1] + right[1], label)


def _bool_domain(expr, domains, fresh):
    try:
        coeffs, const = expr_lin(expr, domains, fresh)
    except Opaque:
        return
    if const == 0 and len(coeffs) == 1:
        (var, coeff), = coeffs.items()
        if coeff == 1:
            domains.setdefault('bool:' + var, lin({var: -1}, 0))
            domains.setdefault('boolhi:' + var, lin({var: 1}, -1))


def _neg_cases(a, domains, fresh):
    """DNF for negation where the linear fragment is exact."""
    t = a[0]
    if t == 'and':
        out = ([], [])
        for part in a[1]:
            out = _or_pair(out, _neg_cases(part, domains, fresh),
                           'not-and')
        return out
    if t == 'or':
        out = ([[]], [])
        for part in a[1]:
            out = _and_pair(out, _neg_cases(part, domains, fresh),
                            'not-or')
        return out
    if t == 'arrow':
        return _and_pair(deep_cases(a[1], domains, fresh),
                         _neg_cases(a[2], domains, fresh),
                         'not-arrow')
    if t == 'iff':
        return _or_pair(
            _and_pair(deep_cases(a[1], domains, fresh),
                      _neg_cases(a[2], domains, fresh), 'not-iff'),
            _and_pair(_neg_cases(a[1], domains, fresh),
                      deep_cases(a[2], domains, fresh), 'not-iff'),
            'not-iff')
    if t == 'not':
        return deep_cases(a[1], domains, fresh)
    if t in ('binder', 'lambda'):
        return [[]], ['negated-binder']
    if t == 'atom':
        if a[1] == 'true':
            return [], []
        if a[1] == 'false':
            return [[]], []
        return [[]], ['negated-atom:' + a[1]]
    if t == 'cmp':
        flip = {'==': '!=', '!=': '==', '<=': '>', '<': '>=',
                '>=': '<', '>': '<='}[a[1]]
        return deep_cases(('cmp', flip, a[2], a[3]), domains, fresh)
    if t == 'app':
        head, args = a[1], a[2]
        h = head[1] if head[0] == 'atom' else None
        try:
            if h == 'specs.clusterOk' and len(args) == 1:
                return [_cmp_forms('<', args[0], ('num', 2),
                                   domains, fresh),
                        _cmp_forms('>', args[0],
                                   ('num', 268435446),
                                   domains, fresh)], []
            if h == 'specs.z_le' and len(args) == 2:
                return [_cmp_forms('<', args[1], args[0],
                                   domains, fresh)], []
            if h == 'specs.z_in' and len(args) == 2:
                return [_cmp_forms('<', args[0], ('num', 0),
                                   domains, fresh),
                        _cmp_forms('>', args[0], args[1],
                                   domains, fresh)], []
            if h == 'specs.z_pos_in' and len(args) == 2:
                return [_cmp_forms('<', args[0], ('num', 1),
                                   domains, fresh),
                        _cmp_forms('>', args[0], args[1],
                                   domains, fresh)], []
            if h == 'specs.z_between' and len(args) == 3:
                return [_cmp_forms('<', args[0], ('num', 0),
                                   domains, fresh),
                        _cmp_forms('<', args[0], args[1],
                                   domains, fresh),
                        _cmp_forms('>', args[0], args[2],
                                   domains, fresh)], []
        except Opaque:
            pass
        return [[]], ['negated:' + _atom_name(a)]
    return [[]], ['negated:' + _atom_name(a)]


def deep_cases(a, domains, fresh):
    """Clause AST -> (cases, opaque_atoms). Each case is a list of
    Lin forms (conjunction). Opaque atoms are recorded, not dropped."""
    t = a[0]
    if t == 'and':
        out = ([[]], [])
        for part in a[1]:
            out = _and_pair(out, deep_cases(part, domains, fresh))
        return out
    if t == 'or':
        out = ([], [])
        for part in a[1]:
            out = _or_pair(out, deep_cases(part, domains, fresh))
        return out
    if t == 'arrow':
        return _or_pair(_neg_cases(a[1], domains, fresh),
                        deep_cases(a[2], domains, fresh), 'arrow')
    if t == 'iff':
        return _or_pair(
            _and_pair(deep_cases(a[1], domains, fresh),
                      deep_cases(a[2], domains, fresh), 'iff'),
            _and_pair(_neg_cases(a[1], domains, fresh),
                      _neg_cases(a[2], domains, fresh), 'iff'),
            'iff')
    if t == 'binder':
        cases, opaque = deep_cases(a[4], domains, fresh)
        return cases, opaque + ['binder:' + a[1]]
    if t == 'lambda':
        cases, opaque = deep_cases(a[2], domains, fresh)
        return cases, opaque + ['binder:' + a[1]]
    if t == 'not':
        return _neg_cases(a[1], domains, fresh)
    if t == 'cmp':
        if a[2][0] == 'arith' and a[2][1] == '%' or \
                a[3][0] == 'arith' and a[3][1] == '%':
            return [[]], ['mod:' + _atom_name(a)]
        # andb equation: r == andb x y -> cases (x=0,r=0),(x=1,r=y)
        for side, other in ((a[2], a[3]), (a[3], a[2])):
            if (a[1] == '==' and side[0] == 'app'
                    and side[1] == ('atom', 'specs.andb')
                    and len(side[2]) == 2):
                x, y = side[2]
                for expr in (other, x, y):
                    _bool_domain(expr, domains, fresh)
                try:
                    c1 = _cmp_forms('==', other, ('num', 0),
                                    domains, fresh) \
                        + _cmp_forms('==', x, ('num', 0),
                                     domains, fresh)
                    c2 = _cmp_forms('==', other, y, domains, fresh) \
                        + _cmp_forms('==', x, ('num', 1),
                                     domains, fresh)
                except Opaque:
                    return [[]], [_atom_name(a)]
                return [c1, c2], []
        try:
            if a[1] == '!=':
                return [_cmp_forms('<', a[2], a[3], domains, fresh),
                        _cmp_forms('>', a[2], a[3], domains, fresh)], []
            return [_cmp_forms(a[1], a[2], a[3], domains, fresh)], []
        except Opaque:
            return [[]], [_atom_name(a)]
    if t == 'app':
        head, args = a[1], a[2]
        h = head[1] if head[0] == 'atom' else None
        if h in ('specs.is_ok', 'specs.is_err', 'specs.is_some',
                 'specs.is_none') and len(args) == 1:
            code = {'specs.is_ok': 0, 'specs.is_err': 1,
                    'specs.is_some': 2, 'specs.is_none': 3}[h]
            v = 'tag:' + _atom_name(args[0])
            domains.setdefault(v + ':lo', lin({v: -1}, 0))
            domains.setdefault(v + ':hi', lin({v: 1}, -3))
            return [_cmp_forms('==', ('atom', v), ('num', code),
                               domains, fresh)], []
        try:
            if h == 'specs.clusterOk' and len(args) == 1:
                return [_cmp_forms('<=', ('num', 2), args[0],
                                   domains, fresh)
                        + _cmp_forms('<=', args[0],
                                     ('num', 268435446),
                                     domains, fresh)], []
            if h == 'specs.IsPowerOfTwo' and len(args) == 1:
                return [_cmp_forms('==', args[0], ('num', n),
                                   domains, fresh)
                        for n in (1, 2, 4, 8, 16, 32, 64, 128)], []
            if h in ('specs.z_le', 'specs.z_in', 'specs.z_pos_in',
                     'specs.z_between'):
                arity = 3 if h == 'specs.z_between' else 2
                if len(args) != arity:
                    return [[]], [_atom_name(a)]
                bounds = {'specs.z_le': [('<=', 0, 1)],
                          'specs.z_in': [('>=', 0, None),
                                         ('<=', 0, 1)],
                          'specs.z_pos_in': [('>=', 0, 'one'),
                                             ('<=', 0, 1)],
                          'specs.z_between': [('>=', 0, None),
                                              ('>=', 0, 1),
                                              ('<=', 0, 2)]}
                forms = []
                for op, i, j in bounds[h]:
                    rhs = ('num', 0) if j is None else \
                        ('num', 1) if j == 'one' else args[j]
                    forms += _cmp_forms(op, args[i], rhs,
                                        domains, fresh)
                return [forms], []
        except Opaque:
            return [[]], [_atom_name(a)]
        if h and h.startswith('specs.fin_le') and len(args) == 2:
            # float bound: opaque unless both sides linear atoms;
            # record as linear form over float vars (bounds only,
            # NaN semantics NOT modelled - flagged opaque-float)
            return [[]], ['float:' + _atom_name(a)]
        return [[]], [_atom_name(a)]
    return [[]], [_atom_name(a)]


def analyse_clause(body):
    """One clause text -> dict with parse/linear/opaque status."""
    counter = [0]

    def fresh(p):
        counter[0] += 1
        return f'{p}{counter[0]}'

    try:
        ast = parse_clause(body)
    except ParseError as e:
        return {'parsed': False, 'error': str(e)}
    domains = {}
    try:
        cases, opaque = deep_cases(ast, domains, fresh)
    except Exception as e:      # checker limit, reported opaque
        return {'parsed': True, 'status': 'opaque', 'cases': 0,
                'forms': 0,
                'opaque': ['deep-opaque:' + type(e).__name__],
                'domain_forms': len(domains)}
    nforms = sum(len(c) for c in cases)
    status = ('linear' if not opaque else
              'linear+opaque' if nforms else 'opaque')
    return {'parsed': True, 'status': status, 'cases': len(cases),
            'forms': nforms, 'opaque': sorted(set(opaque)),
            'domain_forms': len(domains)}


def deep_report(root, cache_path=None):
    """Deep-analyse every clause; per-component timing + cache."""
    clauses = extract(root)
    guids = {}
    idx = os.path.join(root, 'docs', 'GUID-INDEX.json')
    if os.path.exists(idx):
        try:
            data = json.load(open(idx))
            items = data if isinstance(data, list) else data.get('entries', [])
            for e in items:
                if isinstance(e, dict) and 'component' in e:
                    guids[e['component']] = e.get('guid', '')
        except Exception:
            pass
    cache = {}
    if cache_path and os.path.exists(cache_path):
        try:
            cache = json.load(open(cache_path))
        except Exception:
            cache = {}
    by_comp = {}
    for c in clauses:
        by_comp.setdefault(c['component'], []).append(c)
    totals = {'linear': 0, 'linear+opaque': 0, 'opaque': 0, 'unparsed': 0}
    tier_c = {'linear': 0, 'linear+opaque': 0, 'opaque': 0, 'unparsed': 0}
    opaque_atoms = {}
    per_comp = {}
    t_all = time.time()
    for comp, cs in sorted(by_comp.items()):
        t0 = time.time()
        h = component_hash(root, comp)
        key = comp
        hit = (cache.get(key, {}).get('hash') == h and
               cache.get(key, {}).get('version') == DEEP_CACHE_VERSION)
        if hit:
            results = cache[key]['results']
        else:
            results = [analyse_clause(c['body']) for c in cs]
            cache[key] = {'hash': h, 'version': DEEP_CACHE_VERSION,
                          'guid': guids.get(comp, ''),
                          'results': results}
        per_comp[comp] = {'clauses': len(cs), 'cache_hit': hit,
                          'seconds': round(time.time() - t0, 4)}
        for c, r in zip(cs, results):
            st = r['status'] if r['parsed'] else 'unparsed'
            totals[st] += 1
            if tier(c['body']) == 'C':
                tier_c[st] += 1
            for o in r.get('opaque', []):
                opaque_atoms[o] = opaque_atoms.get(o, 0) + 1
    if cache_path:
        json.dump(cache, open(cache_path, 'w'), sort_keys=True)
    slowest = sorted(per_comp.items(), key=lambda kv: -kv[1]['seconds'])[:5]
    return {'clauses': len(clauses), 'deep_status': totals,
            'tier_C_deep_status': tier_c,
            'opaque_atom_kinds': len(opaque_atoms),
            'seconds': round(time.time() - t_all, 3),
            'cache_hits': sum(v['cache_hit'] for v in per_comp.values()),
            'components': len(per_comp),
            'slowest_components': {k: v for k, v in slowest}}
