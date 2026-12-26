"""Tiny trusted kernel: QF linear arithmetic over rationals.

Proves  hyps |- goal  where hyps/goal are linear (in)equalities by
Fourier-Motzkin elimination with Farkas coefficient tracking.
The certificate is just the non-negative multipliers; `verify_cert`
re-checks it with plain rational arithmetic and shares no search code
with the prover. That verifier (~30 lines) is the trusted base.
"""
from fractions import Fraction
from dataclasses import dataclass
from .trusted import verify_cert  # trusted base, see trusted.py/PROOF.md

@dataclass(frozen=True)
class Lin:
    """sum(coeffs[v]*v) + const  <= 0   (strict if strict)"""
    coeffs: tuple  # tuple[(var, Fraction)] sorted
    const: Fraction = Fraction(0)
    strict: bool = False
    def coeff(self, v):
        return sum((c for var, c in self.coeffs if var == v),
                   Fraction(0))
    def vars(self):
        return [v for v, _ in self.coeffs]

def lin(coeffs, const=0, strict=False):
    items = tuple(sorted((v, Fraction(c)) for v, c in coeffs.items() if c))
    return Lin(items, Fraction(const), strict)

def scale(a, k):
    """Scale an inequality by a positive factor (only sound use)."""
    k = Fraction(k)
    if k <= 0:
        raise ValueError('scale factor must be positive')
    return Lin(tuple((v, c * k) for v, c in a.coeffs), a.const * k, a.strict)

def add(a, b):
    d = {}
    for v, c in a.coeffs + b.coeffs:
        d[v] = d.get(v, Fraction(0)) + c
    return lin(d, a.const + b.const, a.strict or b.strict)

def neg(a):
    """Negate the linear expression (not the proposition)."""
    return Lin(tuple((v, -c) for v, c in a.coeffs), -a.const, False)

# --- prover (untrusted search) -------------------------------------------
def prove(hyps, goal):
    """Return Farkas multipliers [m_i>=0] with sum m_i*hyps_i == -goal
    (as linear forms, const <= goal const slack), or None.
    Equality hyps are passed as two inequalities by the caller.
    Negate goal, add as hypothesis, FM-eliminate all vars tracking
    multipliers; a derived  0 <= c<0  (or 0<0) gives the certificate.
    Multiplier for the negated goal must come out > 0; we normalise.
    """
    rows = [(h, [Fraction(1) if i == j else Fraction(0) for i in range(len(hyps) + 1)])
            for j, h in enumerate(hyps)]
    gneg = Lin(goal.coeffs, goal.const, not goal.strict)  # negate: <=0 becomes >0 i.e. -form<0
    gneg = neg(Lin(goal.coeffs, goal.const, False))
    gneg = Lin(gneg.coeffs, gneg.const, not goal.strict)
    rows.append((gneg, [Fraction(0)] * len(hyps) + [Fraction(1)]))
    allvars = sorted({v for h, _ in rows for v in h.vars()})
    for v in allvars:
        pos = [(h, m) for h, m in rows if h.coeff(v) > 0]
        neg_ = [(h, m) for h, m in rows if h.coeff(v) < 0]
        zero = [(h, m) for h, m in rows if h.coeff(v) == 0]
        new = list(zero)
        for hp, mp in pos:
            for hn, mn in neg_:
                # eliminate v: (-cn)*hp + (cp)*hn, both multipliers >0
                cp, cn = hp.coeff(v), hn.coeff(v)
                h = add(scale(hp, -cn), scale(hn, cp))
                m = [(-cn) * a + cp * b for a, b in zip(mp, mn)]
                new.append((h, m))
        rows = new
        if len(rows) > 1200:
            return None  # resource bound: honest failure, not a proof
    for h, m in rows:
        if not h.coeffs and (h.const > 0 or (h.const == 0 and h.strict)):
            if m[-1] == 0:
                # Hypotheses alone contradictory. This certifies
                # goals whose coefficients the contradiction cone
                # can match (e.g. the empty-coefficient False goal
                # used for unsatisfiability); the Farkas form
                # cannot express ex-falso for arbitrary goals, so
                # only return it if the trusted verifier accepts.
                cert = list(m[:-1])
                return cert if verify_cert(hyps, goal, cert) else None
            cert = [x / m[-1] for x in m[:-1]]
            return cert if verify_cert(hyps, goal, cert) else None
    return None
