"""Executable specification of certificate semantics. Independent of
trusted.py implementation: direct evaluation, no shared helpers.
INTERIM evidence only -- this is testing, NOT a formal proof."""
from fractions import Fraction

def eval_lin(form, env):
    return sum((c * env[v] for v, c in form.coeffs), form.const)

def holds(form, env):
    v = eval_lin(form, env)
    return v < 0 if form.strict else v <= 0

def spec_accepts(hyps, goal, mults):
    """Certificate definition, stated directly."""
    if len(mults) != len(hyps) or any(m < 0 for m in mults):
        return False
    variables = {v for h in hyps for v, _ in h.coeffs} | {v for v, _ in goal.coeffs}
    for v in variables:
        lhs = sum((m * dict(h.coeffs).get(v, Fraction(0))
                   for m, h in zip(mults, hyps)), Fraction(0))
        if lhs != dict(goal.coeffs).get(v, Fraction(0)):
            return False
    slack = sum((m * h.const for m, h in zip(mults, hyps)), Fraction(0)) - goal.const
    if goal.strict:
        return slack > 0 or (slack == 0 and any(m > 0 and h.strict for m, h in zip(mults, hyps)))
    return slack >= 0
