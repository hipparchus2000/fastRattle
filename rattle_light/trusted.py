"""TRUSTED BASE of fastRattleCheck. Everything else is untrusted.

verify_cert(hyps, goal, mults) -> bool
  hyps/goal: objects with .coeffs tuple[(var, Fraction)], .const Fraction,
             .strict bool, meaning  sum(coeffs[v]*v) + const <= 0
             (strict: < 0).
  mults: Farkas multipliers, one per hypothesis.
Accepts iff every mult >= 0, sum(m_i * hyp_i) has exactly goal's
coefficients, and const slack >= 0 (strict goal: slack > 0, or a strict
hypothesis used with positive multiplier). Then hyps |- goal.
Imports: fractions only. No search, no parser, no prover code.
"""
from fractions import Fraction

def verify_cert(hyps, goal, mults):
    if len(mults) != len(hyps) or any(m < 0 for m in mults):
        return False
    acc = {}
    for v, c in goal.coeffs:      # sum duplicates, never last-wins
        acc[v] = acc.get(v, Fraction(0)) - c
    const = -goal.const
    strict_used = False
    for m, h in zip(mults, hyps):
        if m:
            strict_used = strict_used or h.strict
            const += m * h.const
            for v, c in h.coeffs:
                acc[v] = acc.get(v, Fraction(0)) + m * c
    if any(c != 0 for c in acc.values()):
        return False
    if goal.strict:
        return const > 0 or (const == 0 and strict_used)
    return const >= 0
