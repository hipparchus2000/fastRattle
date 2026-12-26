"""VC generation for a toy imperative fragment + compiler checks.

Statements: assign, if/else, seq, assert, index (bounds obligation),
add_checked (overflow obligation). Weakest-precondition over linear
arithmetic goals; each VC discharged by kernel.prove and the Farkas
certificate re-checked by kernel.verify_cert. Unproved VC = failure
reported, never silently dropped. Later VCs may assume an earlier
assert/bounds/overflow fact, so a function is proved only when
*all* returned VCs are proved.
"""
from fractions import Fraction
from .kernel import lin, prove, verify_cert, add, scale, neg

# expressions: ('var',name) ('const',n) ('add',a,b) ('sub',a,b) ('mul',k,a)
def expr_lin(e, env=None):
    """Linear form coeffs/const for expression; env maps var->(coeffs,const)."""
    env = env or {}
    t = e[0]
    if t == 'const':
        return {}, Fraction(e[1])
    if t == 'var':
        if e[1] in env:
            c, k = env[e[1]]
            return dict(c), k
        return {e[1]: Fraction(1)}, Fraction(0)
    if t in ('add', 'sub'):
        ca, ka = expr_lin(e[1], env); cb, kb = expr_lin(e[2], env)
        s = 1 if t == 'add' else -1
        for v, c in cb.items():
            ca[v] = ca.get(v, Fraction(0)) + s * c
        return {v: c for v, c in ca.items() if c}, ka + s * kb
    if t == 'mul':
        c, k = expr_lin(e[2], env)
        return {v: x * e[1] for v, x in c.items()}, k * e[1]
    raise ValueError(e)

def cmp_forms(op, a, b, env=None):
    """Conjunctive comparison as Lin forms (== is two forms).
    != is disjunctive and raises ValueError here."""
    if op == '==':
        return [cmp_lin('<=', a, b, env), cmp_lin('>=', a, b, env)]
    if op == '!=':
        raise ValueError('!= is disjunctive')
    return [cmp_lin(op, a, b, env)]


def cmp_lin(op, a, b, env=None):
    """a op b  as Lin <= 0 (single-form ops only)."""
    ca, ka = expr_lin(a, env); cb, kb = expr_lin(b, env)
    d = dict(ca)
    for v, c in cb.items():
        d[v] = d.get(v, Fraction(0)) - c
    const = ka - kb
    if op == '<=': return lin(d, const)
    if op == '<':  return lin(d, const, strict=True)
    if op == '>=': return lin({v: -c for v, c in d.items()}, -const)
    if op == '>':  return lin({v: -c for v, c in d.items()}, -const, strict=True)
    raise ValueError(op)

def check_function(requires, body, ensures):
    """requires/ensures: list of (op,a,b). Returns list of VC results.
    Straight-line + if: symbolic execution collecting path conditions."""
    hyps0 = []
    for op, a, b in requires:
        if op == '!=':
            raise ValueError('!= in requires is disjunctive')
        hyps0 += cmp_forms(op, a, b)
    results = []
    def discharge(name, hyps, goal):
        cert = prove(hyps, goal)
        ok = cert is not None and verify_cert(hyps, goal, cert)
        results.append({'vc': name, 'proved': ok,
                        'cert_size': len(cert) if cert else None})
        return ok
    def discharge_cmp(name, hyps, op, a, b, env):
        if op == '!=':
            # a != b  iff  a < b or a > b: proved if either side is
            oks = []
            for side in ('<', '>'):
                goal = cmp_lin(side, a, b, env)
                cert = prove(hyps, goal)
                oks.append(cert is not None and
                           verify_cert(hyps, goal, cert))
            results.append({'vc': name, 'proved': any(oks),
                            'cert_size': None})
            return any(oks)
        return all([discharge(name, hyps, goal)
                    for goal in cmp_forms(op, a, b, env)])
    def run(stmts, env, hyps, path):
        if not stmts:
            for i, (op, a, b) in enumerate(ensures):
                discharge_cmp(f'{path}/ensures[{i}]', hyps, op, a, b, env)
            return
        s, rest = stmts[0], stmts[1:]
        if s[0] == 'assign':
            env2 = dict(env); env2[s[1]] = expr_lin(s[2], env)
            run(rest, env2, hyps, path)
        elif s[0] == 'assert':
            op, a, b = s[1]
            discharge_cmp(f'{path}/assert', hyps, op, a, b, env)
            if op == '!=':
                run(rest, env, hyps + [cmp_lin('<', a, b, env)],
                    path + '/assert-lt')
                run(rest, env, hyps + [cmp_lin('>', a, b, env)],
                    path + '/assert-gt')
            else:
                run(rest, env, hyps + cmp_forms(op, a, b, env), path)
        elif s[0] == 'index':
            # compiler bounds check: 0 <= idx < length
            discharge(f'{path}/bounds-lo', hyps,
                      cmp_lin('>=', s[1], ('const', 0), env))
            discharge(f'{path}/bounds-hi', hyps,
                      cmp_lin('<', s[1], s[2], env))
            run(rest, env, hyps + [
                cmp_lin('>=', s[1], ('const', 0), env),
                cmp_lin('<', s[1], s[2], env)], path)
        elif s[0] == 'add_checked':
            # overflow check for u32: 0 <= a+b <= 2^32-1, result assigned
            total = ('add', s[2], s[3])
            discharge(f'{path}/overflow-hi', hyps,
                      cmp_lin('<=', total, ('const', 2**32 - 1), env))
            discharge(f'{path}/overflow-lo', hyps,
                      cmp_lin('>=', total, ('const', 0), env))
            env2 = dict(env); env2[s[1]] = expr_lin(total, env)
            run(rest, env2, hyps + [
                cmp_lin('<=', total, ('const', 2**32 - 1), env),
                cmp_lin('>=', total, ('const', 0), env)], path)
        elif s[0] == 'if':
            op, a, b = s[1]
            if op == '==':
                run(list(s[2]) + rest, dict(env),
                    hyps + cmp_forms(op, a, b, env), path + '/then')
                run(list(s[3]) + rest, dict(env),
                    hyps + [cmp_lin('<', a, b, env)], path + '/else-lt')
                run(list(s[3]) + rest, dict(env),
                    hyps + [cmp_lin('>', a, b, env)], path + '/else-gt')
            elif op == '!=':
                run(list(s[2]) + rest, dict(env),
                    hyps + [cmp_lin('<', a, b, env)], path + '/then-lt')
                run(list(s[2]) + rest, dict(env),
                    hyps + [cmp_lin('>', a, b, env)], path + '/then-gt')
                run(list(s[3]) + rest, dict(env),
                    hyps + cmp_forms('==', a, b, env), path + '/else')
            else:
                cond = cmp_lin(op, a, b, env)
                flip = {'<=': '>', '<': '>=', '>=': '<', '>': '<='}[op]
                ncond = cmp_lin(flip, a, b, env)
                run(list(s[2]) + rest, dict(env), hyps + [cond],
                    path + '/then')
                run(list(s[3]) + rest, dict(env), hyps + [ncond],
                    path + '/else')
        else:
            raise ValueError(s)
    run(list(body), {}, hyps0, 'fn')
    return results
