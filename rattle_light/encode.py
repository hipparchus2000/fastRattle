"""Clause -> linear-form encoder (trusted-for-meaning, see PROOF.md).

Encodes a clause AST as a conjunction of kernel Lin forms
(sum coeffs*v + const <= 0, strict < 0). Only conjunctions of
linear (in)equalities are encodable; disjunction, implication and
!= raise UnsupportedClause rather than being silently weakened.

Clause AST (tuples):
  ('cmp', op, a, b)        op in <= < >= > ==   (== = two forms)
  ('and', [clause, ...])
  ('bool', name, value)    bool var equals True/False; domain 0<=b<=1
  ('enum_eq', name, tag, tags)  enum var equals tag; codes = index in
                           tags; domain 0<=e<len(tags)
  ('result_is', name, 'ok'|'err'|'some'|'none')
                           tag codes ok=0 err=1 some=2 none=3
  ('helper', name, [expr...])  specs helper unfolding:
      z_le(a,b)        a <= b                 (signed)
      z_in(x,n)        0 <= x <= n
      z_pos_in(x,n)    1 <= x <= n
      z_between(x,lo,hi) lo <= x <= hi        (lo,hi nat in Rattle;
                           x>=0 implied when lo>=0)
    Helper semantics copied from components/*/specs/Lib.antt
    definitions (z_in/z_pos_in/z_between are existential-nat
    witnesses: exactly the bounds above, checked 26 Dec 2026).

Expr AST: ('var',n) ('const',k) ('add',a,b) ('sub',a,b)
          ('mul',k,a) ('len',name)  -> variable 'len:name', domain >=0
Domain forms for len/bool/enum/result vars are emitted once each,
so an out-of-domain environment never satisfies the encoding.
"""
from fractions import Fraction
from .kernel import lin
from .vcgen import expr_lin


class UnsupportedClause(ValueError):
    pass


def _expr(e, domains, allow_coded=False):
    if e[0] == 'var' and not allow_coded and e[1].startswith(
            ('len:', 'bool:', 'enum:', 'result:')):
        raise UnsupportedClause(f'reserved variable name {e[1]!r}')
    if e[0] == 'len':
        if ':' in e[1]:
            raise UnsupportedClause(f'bad length name {e[1]!r}')
        v = 'len:' + e[1]
        domains.setdefault(v, lin({v: -1}, 0))          # len >= 0
        return {v: Fraction(1)}, Fraction(0)
    if e[0] in ('add', 'sub'):
        ca, ka = _expr(e[1], domains)
        cb, kb = _expr(e[2], domains)
        s = 1 if e[0] == 'add' else -1
        for v, c in cb.items():
            ca[v] = ca.get(v, Fraction(0)) + s * c
        return {v: c for v, c in ca.items() if c}, ka + s * kb
    if e[0] == 'mul':
        c, k = _expr(e[2], domains)
        return {v: x * e[1] for v, x in c.items() if x * e[1]}, k * e[1]
    try:
        return expr_lin(e)                               # var / const
    except Exception as exc:
        raise UnsupportedClause(f'expr {e!r} not encodable') from exc


def _cmp(op, a, b, domains, allow_coded=False):
    if op == '==':
        ca, ka = _expr(a, domains, allow_coded)
        cb, kb = _expr(b, domains, allow_coded)
        d = dict(ca)
        for v, c in cb.items():
            d[v] = d.get(v, Fraction(0)) - c
        return [lin(d, ka - kb), lin({v: -c for v, c in d.items()}, kb - ka)]
    if op in ('<=', '<', '>=', '>'):
        # route through vcgen.cmp_lin on pre-linearised exprs is not
        # possible (it takes AST), so rebuild via _expr + same signs:
        ca, ka = _expr(a, domains, allow_coded)
        cb, kb = _expr(b, domains, allow_coded)
        d = dict(ca)
        for v, c in cb.items():
            d[v] = d.get(v, Fraction(0)) - c
        const = ka - kb
        if op == '<=':
            return [lin(d, const)]
        if op == '<':
            return [lin(d, const, strict=True)]
        if op == '>=':
            return [lin({v: -c for v, c in d.items()}, -const)]
        return [lin({v: -c for v, c in d.items()}, -const, strict=True)]
    raise UnsupportedClause(f'op {op!r} not encodable as conjunction')


def encode(clause):
    """Clause AST -> list[Lin] conjunction (incl. domain forms)."""
    domains = {}
    forms = _encode(clause, domains)
    return forms + list(domains.values())


def _encode(clause, domains):
    t = clause[0]
    if t == 'cmp':
        return _cmp(clause[1], clause[2], clause[3], domains)
    if t == 'and':
        out = []
        for c in clause[1]:
            out += _encode(c, domains)
        return out
    if t == 'bool':
        _, name, value = clause
        if ':' in name or not isinstance(value, bool):
            raise UnsupportedClause(f'bool clause {clause!r}')
        v = 'bool:' + name
        domains.setdefault(v + ':lo', lin({v: -1}, 0))
        domains.setdefault(v + ':hi', lin({v: 1}, -1))
        return _cmp('==', ('var', v), ('const', 1 if value else 0), domains, True)
    if t == 'enum_eq':
        _, name, tag, tags = clause
        if ':' in name:
            raise UnsupportedClause(f'enum name {name!r}')
        if tag not in tags:
            raise UnsupportedClause(f'tag {tag!r} not in {tags!r}')
        v = 'enum:' + name
        domains.setdefault(v + ':lo', lin({v: -1}, 0))
        domains.setdefault(v + ':hi', lin({v: 1}, -(len(tags) - 1)))
        return _cmp('==', ('var', v), ('const', tags.index(tag)), domains, True)
    if t == 'result_is':
        _, name, which = clause
        if ':' in name or which not in ('ok', 'err', 'some', 'none'):
            raise UnsupportedClause(which)
        return _result(name, which, domains)
    if t == 'helper':
        _, name, args = clause
        if name == 'z_le' and len(args) == 2:
            return _cmp('<=', args[0], args[1], domains)
        if name == 'z_in' and len(args) == 2:
            return (_cmp('>=', args[0], ('const', 0), domains)
                    + _cmp('<=', args[0], args[1], domains))
        if name == 'z_pos_in' and len(args) == 2:
            return (_cmp('>=', args[0], ('const', 1), domains)
                    + _cmp('<=', args[0], args[1], domains))
        if name == 'z_between' and len(args) == 3:
            return (_cmp('>=', args[0], args[1], domains)
                    + _cmp('<=', args[0], args[2], domains)
                    + _cmp('>=', args[0], ('const', 0), domains))
        if name == 'clusterOk' and len(args) == 1:
            # specs: clusterOk c = 2 <= c x c <= 268435446
            return (_cmp('>=', args[0], ('const', 2), domains)
                    + _cmp('<=', args[0], ('const', 268435446), domains))
        raise UnsupportedClause(f'helper {name!r}/{len(args)}')
    raise UnsupportedClause(f'clause {t!r} not encodable as conjunction')


def _result(name, which, domains):
    v = 'result:' + name
    domains.setdefault(v + ':lo', lin({v: -1}, 0))
    domains.setdefault(v + ':hi', lin({v: 1}, -3))
    code = {'ok': 0, 'err': 1, 'some': 2, 'none': 3}[which]
    return _cmp('==', ('var', v), ('const', code), domains, True)
