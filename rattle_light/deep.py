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

Extension (1 Jan 2027, Jeff: do more of what Rattle does,
optionally): --deep additionally encodes, all labelled in the
report's relaxations census,
  fin_le/fin_lt/fin_eq   linear float bounds over exact fin*
                         constants (relaxation: NaN exclusion
                         is lost, so this is inconsistency-
                         sound only, never goal-proving)
  constructor/enum/list  equality coded by constructor tag /
  equality               ground value, so distinct constructors
                         contradict (exact abstraction)
  negated is_ok/...      tag != code cases (exact)
  x / k, x % k (num k)   div/mod relaxation x = kq + r,
                         |r| < k, rational q (inconsistency-
                         sound only)
  unknown function apps  uninterpreted-function abstraction:
  / nonlinear products   one variable per syntactic expression
                         (inconsistency-sound only)
Relaxations apply only where relax=True (deep census and
invariant inconsistency checks). Goal proving (bodycheck
prop_dnf with relax=False) keeps fin/mod/apps opaque, so a
relaxed encoding can never manufacture a proof. Binders
(universal quantification) and structural predicates remain
opaque in every mode: instantiation would be a necessary
condition only and is not counted as coverage.
"""
import os, json, time, hashlib, re
from fractions import Fraction
from .kernel import lin, prove
from .parser import parse_clause, print_clause, ParseError
from .classify import extract, tier, component_hash

MAX_CASES = 32
DEEP_CACHE_VERSION = 3


class Opaque(Exception):
    pass


def _atom_name(a):
    return print_clause(a)


def fin_constant(name):
    """specs.fin* constant name -> exact Fraction value, or None.

    Definitions copied from components/*/specs/Lib.antt, where
    fin sign m (pos e) = (-1)^sign * m * 2^e and the constant
    names state their values (fin80 = 5*2^4, fin_2pow31,
    fin16777216, fin1e36 = 10^36, fin_max = 16777215*2^104).
    fin_inf/fin_neg_inf return the strings 'inf'/'-inf'.
    fin_neg0 is -0.0: value 0 here (sign lost, exact for
    inequalities, weaker for equality -- relaxations census
    records float use, and goal proving never uses this path
    for fin_eq because fin_eq encoding is relax-only).
    """
    if not name.startswith('specs.fin'):
        return None
    s = name[len('specs.fin'):]
    if s in ('_le', '_lt', '_eq'):
        return None
    if s == '_inf':
        return 'inf'
    if s == '_neg_inf':
        return '-inf'
    neg = False
    if s.startswith('_neg'):
        neg, s = True, s[4:]
    elif s.startswith('neg'):
        neg, s = True, s[3:]
    if s.startswith('_'):
        s = s[1:]
    if s == 'max':
        v = Fraction(16777215) * 2 ** 104
    elif re.fullmatch(r'2pow[0-9]+', s):
        v = Fraction(2) ** int(s[4:])
    elif re.fullmatch(r'[0-9]+e[0-9]+', s):
        mant, exp = s.split('e')
        v = Fraction(int(mant)) * 10 ** int(exp)
    elif re.fullmatch(r'[0-9]+m', s):
        v = Fraction(int(s[:-1])) * 10 ** 6
    elif re.fullmatch(r'[0-9]+', s):
        v = Fraction(int(s))
    else:
        return None
    return -v if neg else v


def _abstract(a, relaxed, kind):
    """Uninterpreted-function abstraction variable (relax only)."""
    if relaxed is not None:
        relaxed.add(kind)
    v = 'expr:' + _atom_name(a)
    return {v: Fraction(1)}, Fraction(0)


def expr_lin(a, domains, fresh, relax=False, relaxed=None):
    """Parser-AST expr -> (coeffs, const) or raise Opaque.

    relax=True enables inconsistency-sound relaxations only
    (div/mod rational quotient, uninterpreted-function
    abstraction); goal proving must pass relax=False.
    """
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
        fv = fin_constant(name)
        if isinstance(fv, Fraction):
            return {}, fv
        if fv in ('inf', '-inf'):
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
            c, k = expr_lin(args[0], domains, fresh, relax, relaxed)
            if h == 'pos':
                return c, k
            return {v: -x for v, x in c.items()}, -k - 1
        if relax:
            return _abstract(a, relaxed, 'uninterpreted-app')
        raise Opaque(_atom_name(a))
    if t == 'arith':
        op, x, y = a[1], a[2], a[3]
        if op in ('+', '-'):
            cx, kx = expr_lin(x, domains, fresh, relax, relaxed)
            cy, ky = expr_lin(y, domains, fresh, relax, relaxed)
            s = 1 if op == '+' else -1
            for v, c in cy.items():
                cx[v] = cx.get(v, Fraction(0)) + s * c
            return {v: c for v, c in cx.items() if c}, kx + s * ky
        if op == '*':
            cx, kx = expr_lin(x, domains, fresh, relax, relaxed)
            cy, ky = expr_lin(y, domains, fresh, relax, relaxed)
            if not cx:
                return {v: c * kx for v, c in cy.items()}, ky * kx
            if not cy:
                return {v: c * ky for v, c in cx.items()}, kx * ky
            if relax:
                return _abstract(a, relaxed, 'nonlinear-product')
            raise Opaque(_atom_name(a) + ' (nonlinear)')
        if relax and op in ('/', '%') and y[0] == 'num' and y[1] > 0:
            # Div/mod relaxation: x = k*q + r, |r| < k, rational
            # q. Every true (q, r) satisfies this, so an
            # inconsistency found here is real; satisfiability
            # of the relaxation proves nothing about x / k.
            if relaxed is not None:
                relaxed.add('divmod')
            k = y[1]
            cx, kx = expr_lin(x, domains, fresh, relax, relaxed)
            base = _atom_name(a)
            q, r = 'divq:' + base, 'divr:' + base
            if q not in domains:
                d = dict(cx)
                d[q] = d.get(q, Fraction(0)) - k
                d[r] = d.get(r, Fraction(0)) - 1
                domains[q] = lin(d, kx)
                domains[q + ':ge'] = lin(
                    {v: -c for v, c in d.items()}, -kx)
                domains[r + ':lo'] = lin({r: -1}, -(k - 1))
                domains[r + ':hi'] = lin({r: 1}, -(k - 1))
            v = q if op == '/' else r
            return {v: Fraction(1)}, Fraction(0)
        raise Opaque(_atom_name(a))
    if relax and t in ('list', 'tuple'):
        return _abstract(a, relaxed, 'uninterpreted-app')
    raise Opaque(_atom_name(a))


def _cmp_forms(op, x, y, domains, fresh, relax=False, relaxed=None):
    cx, kx = expr_lin(x, domains, fresh, relax, relaxed)
    cy, ky = expr_lin(y, domains, fresh, relax, relaxed)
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


def _bool_domain(expr, domains, fresh, relax=False, relaxed=None):
    try:
        coeffs, const = expr_lin(expr, domains, fresh, relax, relaxed)
    except Opaque:
        return
    if const == 0 and len(coeffs) == 1:
        (var, coeff), = coeffs.items()
        if coeff == 1:
            domains.setdefault('bool:' + var, lin({var: -1}, 0))
            domains.setdefault('boolhi:' + var, lin({var: 1}, -1))


TAG_CODES = {'specs.is_ok': 0, 'specs.is_err': 1,
             'specs.is_some': 2, 'specs.is_none': 3}


def _tag_forms(h, arg, domains, fresh, negate=False):
    code = TAG_CODES[h]
    v = 'tag:' + _atom_name(arg)
    domains.setdefault(v + ':lo', lin({v: -1}, 0))
    domains.setdefault(v + ':hi', lin({v: 1}, -3))
    if not negate:
        return [_cmp_forms('==', ('atom', v), ('num', code),
                           domains, fresh)]
    return [_cmp_forms('<', ('atom', v), ('num', code),
                       domains, fresh),
            _cmp_forms('>', ('atom', v), ('num', code),
                       domains, fresh)]


def _ground(a):
    """True if AST contains no free variable atoms."""
    t = a[0]
    if t == 'num':
        return True
    if t == 'atom':
        return (a[1] in ('true', 'false', 'None')
                or a[1].startswith(('types.', 'specs.fin'))
                or a[1][:1].isupper())
    if t == 'app':
        return _ground(a[1]) and all(_ground(x) for x in a[2])
    if t in ('list', 'tuple'):
        return all(_ground(x) for x in a[1])
    if t == 'arith':
        return _ground(a[2]) and _ground(a[3])
    return False


def _code_key(rhs):
    """Constructor-coding key for an equality RHS, or None.

    Ground values code by their full printed form; constructor
    applications with payloads code by constructor head only
    (Ok fs and Ok gs share a code, Ok and Err contradict).
    Enum atoms (types.*) code by name. This is an exact
    abstraction: distinct keys are genuinely distinct values.
    """
    t = rhs[0]
    if t == 'atom':
        if rhs[1].startswith('types.') or rhs[1] == 'None' \
                or rhs[1] in ('specs.fin_inf', 'specs.fin_neg_inf'):
            return 'atom:' + rhs[1]
        return None
    if t in ('list', 'tuple'):
        return 'ground:' + _atom_name(rhs) if _ground(rhs) else None
    if t == 'app' and rhs[1][0] == 'atom':
        h = rhs[1][1]
        last = h.rsplit('.', 1)[-1]
        if last[:1].isupper() or h.startswith('types.'):
            if _ground(rhs):
                return 'ground:' + _atom_name(rhs)
            return 'ctor:' + h
    return None


def _coded_cmp(op, lhs, rhs, domains, fresh, registry):
    """atom ==/!= constructor-coded RHS -> cases or None."""
    if lhs[0] != 'atom' or op not in ('==', '!='):
        return None
    key = _code_key(rhs)
    if key is None:
        return None
    if registry is None:
        registry = {}
    reg = registry.setdefault(lhs[1], {})
    if key not in reg:
        reg[key] = len(reg) + 1
    code = reg[key]
    v = 'code:' + lhs[1]
    if op == '==':
        return [_cmp_forms('==', ('atom', v), ('num', code),
                           domains, fresh)]
    return [_cmp_forms('<', ('atom', v), ('num', code),
                       domains, fresh),
            _cmp_forms('>', ('atom', v), ('num', code),
                       domains, fresh)]


def _fin_cases(h, args, domains, fresh, relaxed):
    """fin_le/fin_lt/fin_eq as linear bounds (relax only).

    fin_le x y implies x <= y over the rationals (NaN makes
    fin_le false, infinities are dropped to no constraint);
    the converse does not hold, so this is inconsistency-
    sound only and callers must pass relax=True.
    """
    if relaxed is not None:
        relaxed.add('float-bound')
    op = {'specs.fin_le': '<=', 'specs.fin_lt': '<',
          'specs.fin_eq': '=='}[h]
    x, y = args
    for side in (x, y):
        if side[0] == 'atom' and fin_constant(side[1]) in (
                'inf', '-inf'):
            return [[]]      # bound against infinity: no form
    return [_cmp_forms(op, x, y, domains, fresh,
                       relax=True, relaxed=relaxed)]


def _neg_cases(a, domains, fresh, relax=False, registry=None,
               relaxed=None):
    """DNF for negation where the linear fragment is exact
    (relax=True additionally allows the labelled relaxations)."""
    kw = dict(relax=relax, registry=registry, relaxed=relaxed)
    t = a[0]
    if t == 'and':
        out = ([], [])
        for part in a[1]:
            out = _or_pair(out, _neg_cases(part, domains, fresh, **kw),
                           'not-and')
        return out
    if t == 'or':
        out = ([[]], [])
        for part in a[1]:
            out = _and_pair(out, _neg_cases(part, domains, fresh, **kw),
                            'not-or')
        return out
    if t == 'arrow':
        return _and_pair(deep_cases(a[1], domains, fresh, **kw),
                         _neg_cases(a[2], domains, fresh, **kw),
                         'not-arrow')
    if t == 'iff':
        return _or_pair(
            _and_pair(deep_cases(a[1], domains, fresh, **kw),
                      _neg_cases(a[2], domains, fresh, **kw), 'not-iff'),
            _and_pair(_neg_cases(a[1], domains, fresh, **kw),
                      deep_cases(a[2], domains, fresh, **kw), 'not-iff'),
            'not-iff')
    if t == 'not':
        return deep_cases(a[1], domains, fresh, **kw)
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
        return deep_cases(('cmp', flip, a[2], a[3]), domains, fresh,
                          **kw)
    if t == 'app':
        head, args = a[1], a[2]
        h = head[1] if head[0] == 'atom' else None
        if h in TAG_CODES and len(args) == 1:
            return _tag_forms(h, args[0], domains, fresh,
                              negate=True), []
        try:
            if h == 'specs.clusterOk' and len(args) == 1:
                return [_cmp_forms('<', args[0], ('num', 2),
                                   domains, fresh, relax, relaxed),
                        _cmp_forms('>', args[0],
                                   ('num', 268435446),
                                   domains, fresh, relax, relaxed)], []
            if h == 'specs.z_le' and len(args) == 2:
                return [_cmp_forms('<', args[1], args[0],
                                   domains, fresh, relax, relaxed)], []
            if h == 'specs.z_in' and len(args) == 2:
                return [_cmp_forms('<', args[0], ('num', 0),
                                   domains, fresh, relax, relaxed),
                        _cmp_forms('>', args[0], args[1],
                                   domains, fresh, relax, relaxed)], []
            if h == 'specs.z_pos_in' and len(args) == 2:
                return [_cmp_forms('<', args[0], ('num', 1),
                                   domains, fresh, relax, relaxed),
                        _cmp_forms('>', args[0], args[1],
                                   domains, fresh, relax, relaxed)], []
            if h == 'specs.z_between' and len(args) == 3:
                return [_cmp_forms('<', args[0], ('num', 0),
                                   domains, fresh, relax, relaxed),
                        _cmp_forms('<', args[0], args[1],
                                   domains, fresh, relax, relaxed),
                        _cmp_forms('>', args[0], args[2],
                                   domains, fresh, relax, relaxed)], []
        except Opaque:
            pass
        # Negated fin_le is x > y OR NaN: encoding x > y alone
        # would be stronger than the truth, so it stays opaque
        # even in relax mode.
        return [[]], ['negated:' + _atom_name(a)]
    return [[]], ['negated:' + _atom_name(a)]


def deep_cases(a, domains, fresh, relax=False, registry=None,
               relaxed=None):
    """Clause AST -> (cases, opaque_atoms). Each case is a list of
    Lin forms (conjunction). Opaque atoms are recorded, not dropped.
    relax=True enables labelled inconsistency-sound relaxations;
    goal proving must use relax=False."""
    kw = dict(relax=relax, registry=registry, relaxed=relaxed)
    t = a[0]
    if t == 'and':
        out = ([[]], [])
        for part in a[1]:
            out = _and_pair(out, deep_cases(part, domains, fresh, **kw))
        return out
    if t == 'or':
        out = ([], [])
        for part in a[1]:
            out = _or_pair(out, deep_cases(part, domains, fresh, **kw))
        return out
    if t == 'arrow':
        return _or_pair(_neg_cases(a[1], domains, fresh, **kw),
                        deep_cases(a[2], domains, fresh, **kw), 'arrow')
    if t == 'iff':
        return _or_pair(
            _and_pair(deep_cases(a[1], domains, fresh, **kw),
                      deep_cases(a[2], domains, fresh, **kw), 'iff'),
            _and_pair(_neg_cases(a[1], domains, fresh, **kw),
                      _neg_cases(a[2], domains, fresh, **kw), 'iff'),
            'iff')
    if t == 'binder':
        cases, opaque = deep_cases(a[4], domains, fresh, **kw)
        return cases, opaque + ['binder:' + a[1]]
    if t == 'lambda':
        cases, opaque = deep_cases(a[2], domains, fresh, **kw)
        return cases, opaque + ['binder:' + a[1]]
    if t == 'not':
        return _neg_cases(a[1], domains, fresh, **kw)
    if t == 'cmp':
        if not relax and (a[2][0] == 'arith' and a[2][1] == '%'
                          or a[3][0] == 'arith' and a[3][1] == '%'):
            return [[]], ['mod:' + _atom_name(a)]
        # Constructor/enum/list equality coding (exact).
        for lhs, rhs in ((a[2], a[3]), (a[3], a[2])):
            coded = _coded_cmp(a[1], lhs, rhs, domains, fresh,
                               registry)
            if coded is not None:
                return coded, []
        # andb equation: r == andb x y -> cases (x=0,r=0),(x=1,r=y)
        for side, other in ((a[2], a[3]), (a[3], a[2])):
            if (a[1] == '==' and side[0] == 'app'
                    and side[1] == ('atom', 'specs.andb')
                    and len(side[2]) == 2):
                x, y = side[2]
                for expr in (other, x, y):
                    _bool_domain(expr, domains, fresh, relax, relaxed)
                try:
                    c1 = _cmp_forms('==', other, ('num', 0),
                                    domains, fresh, relax, relaxed) \
                        + _cmp_forms('==', x, ('num', 0),
                                     domains, fresh, relax, relaxed)
                    c2 = _cmp_forms('==', other, y, domains, fresh,
                                    relax, relaxed) \
                        + _cmp_forms('==', x, ('num', 1),
                                     domains, fresh, relax, relaxed)
                except Opaque:
                    return [[]], [_atom_name(a)]
                return [c1, c2], []
        try:
            if a[1] == '!=':
                return [_cmp_forms('<', a[2], a[3], domains, fresh,
                                   relax, relaxed),
                        _cmp_forms('>', a[2], a[3], domains, fresh,
                                   relax, relaxed)], []
            return [_cmp_forms(a[1], a[2], a[3], domains, fresh,
                               relax, relaxed)], []
        except Opaque:
            return [[]], [_atom_name(a)]
    if t == 'app':
        head, args = a[1], a[2]
        h = head[1] if head[0] == 'atom' else None
        if h in TAG_CODES and len(args) == 1:
            return _tag_forms(h, args[0], domains, fresh), []
        if relax and h in ('specs.fin_le', 'specs.fin_lt',
                           'specs.fin_eq') and len(args) == 2:
            try:
                return _fin_cases(h, args, domains, fresh,
                                  relaxed), []
            except Opaque:
                return [[]], ['float:' + _atom_name(a)]
        try:
            if h == 'specs.clusterOk' and len(args) == 1:
                return [_cmp_forms('<=', ('num', 2), args[0],
                                   domains, fresh, relax, relaxed)
                        + _cmp_forms('<=', args[0],
                                     ('num', 268435446),
                                     domains, fresh, relax,
                                     relaxed)], []
            if h == 'specs.IsPowerOfTwo' and len(args) == 1:
                return [_cmp_forms('==', args[0], ('num', n),
                                   domains, fresh, relax, relaxed)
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
                                        domains, fresh, relax, relaxed)
                return [forms], []
        except Opaque:
            return [[]], [_atom_name(a)]
        if h in ('specs.fin_le', 'specs.fin_lt', 'specs.fin_eq'):
            return [[]], ['float:' + _atom_name(a)]
        return [[]], [_atom_name(a)]
    return [[]], [_atom_name(a)]


def analyse_clause(body, relax=True):
    """One clause text -> dict with parse/linear/opaque status.

    Default relax=True is the --deep census: labelled
    inconsistency-sound relaxations count as linear and are
    listed under 'relaxations'. relax=False is the exact
    fragment goal proving may use.
    """
    counter = [0]

    def fresh(p):
        counter[0] += 1
        return f'{p}{counter[0]}'

    try:
        ast = parse_clause(body)
    except ParseError as e:
        return {'parsed': False, 'error': str(e)}
    domains = {}
    relaxed = set()
    try:
        cases, opaque = deep_cases(ast, domains, fresh, relax=relax,
                                   registry={}, relaxed=relaxed)
    except Exception as e:      # checker limit, reported opaque
        return {'parsed': True, 'status': 'opaque', 'cases': 0,
                'forms': 0,
                'opaque': ['deep-opaque:' + type(e).__name__],
                'relaxations': sorted(relaxed),
                'domain_forms': len(domains)}
    nforms = sum(len(c) for c in cases)
    status = ('linear' if not opaque else
              'linear+opaque' if nforms else 'opaque')
    return {'parsed': True, 'status': status, 'cases': len(cases),
            'forms': nforms, 'opaque': sorted(set(opaque)),
            'relaxations': sorted(relaxed),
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
    relaxation_clauses = {}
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
            for kind in r.get('relaxations', []):
                relaxation_clauses[kind] = \
                    relaxation_clauses.get(kind, 0) + 1
    if cache_path:
        json.dump(cache, open(cache_path, 'w'), sort_keys=True)
    slowest = sorted(per_comp.items(), key=lambda kv: -kv[1]['seconds'])[:5]
    return {'clauses': len(clauses), 'deep_status': totals,
            'tier_C_deep_status': tier_c,
            'relaxation_clauses': relaxation_clauses,
            'opaque_atom_kinds': len(opaque_atoms),
            'seconds': round(time.time() - t_all, 3),
            'cache_hits': sum(v['cache_hit'] for v in per_comp.values()),
            'components': len(per_comp),
            'slowest_components': {k: v for k, v in slowest}}
