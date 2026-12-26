"""Differential check: Python trusted.verify_cert vs Lean model definitions.
Generates random dense cases, computes Python verdict, emits Lean #eval of a
Bool mirror of verify (same definitions), compares. Run after Lean install:
  ELAN_HOME=~/workspace/.elan python3 proof/differential.py
"""
import os, random, subprocess, sys
from fractions import Fraction
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from rattle_light.trusted import verify_cert

class F:
    def __init__(s, coeffs, const, strict):
        s.coeffs = tuple((i, c) for i, c in enumerate(coeffs) if c)
        s.const, s.strict = const, strict
        s.dense = coeffs

def rat(r): return f"({r.numerator} / {r.denominator} : Rat)"
def lst(xs): return "[" + ", ".join(xs) + "]"
def form(f): return f"⟨{lst([rat(c) for c in f.dense])}, {rat(f.const)}, {str(f.strict).lower()}⟩"

random.seed(20261226)
cases = []
for _ in range(300):
    nv, nh = random.randint(1,4), random.randint(0,4)
    def rf(): return F([Fraction(random.randint(-3,3), random.choice([1,1,2])) for _ in range(nv)],
                       Fraction(random.randint(-3,3),2), random.random()<0.3)
    hyps, goal = [rf() for _ in range(nh)], rf()
    mults = [Fraction(random.randint(-1,3),2) for _ in range(nh)]
    # sometimes construct accepting cert: goal = combo - slack
    if nh and random.random() < 0.5:
        mults = [Fraction(random.randint(0,3),2) for _ in range(nh)]
        coeffs = [sum(m*h.dense[i] for m,h in zip(mults,hyps)) for i in range(nv)]
        const = sum(m*h.const for m,h in zip(mults,hyps)) - Fraction(random.randint(0,2),2)
        goal = F(coeffs, const, random.random()<0.5)
    cases.append((hyps, goal, mults, verify_cert(hyps, goal, mults)))

lean = open(os.path.join(os.path.dirname(__file__),'lean','FastRattleCheck.lean')).read()
lean = lean.replace('#print axioms verify_sound','')
lean += """
def strictUsedB : List Form -> List Rat -> Bool
  | [], _ => false
  | _ :: _, [] => false
  | h :: hs, m :: ms => (decide (0 < m) && h.strict) || strictUsedB hs ms
def verifyB (hyps : List Form) (goal : Form) (mults : List Rat) : Bool :=
  mults.length == hyps.length &&
  mults.all (fun m => decide (0 ≤ m)) &&
  (List.range (max (comboCoeffs hyps mults).length goal.coeffs.length)).all
    (fun i => coeffAt (comboCoeffs hyps mults) i == coeffAt goal.coeffs i) &&
  (if goal.strict then
     decide (0 < comboConst hyps mults - goal.const) ||
     (comboConst hyps mults - goal.const == 0 && strictUsedB hyps mults)
   else decide (0 ≤ comboConst hyps mults - goal.const))
"""
# strictUsed is Prop with ∨/∧ over decidable parts; decide needs Decidable instance - may fail; fallback in main
for hyps, goal, mults, _ in cases:
    lean += f"#eval verifyB {lst([form(h) for h in hyps])} {form(goal)} {lst([rat(m) for m in mults])}\n"
path = '/tmp/diff_cases.lean'; open(path,'w').write(lean)
elan = os.path.expanduser('~/workspace/.elan/bin/lean')
out = subprocess.run([elan, path], capture_output=True, text=True, timeout=600,
                     env={**os.environ, 'ELAN_HOME': os.path.expanduser('~/workspace/.elan')})
if out.returncode: print(out.stdout[-3000:], out.stderr[-3000:]); sys.exit(1)
vals = [l.strip()=='true' for l in out.stdout.strip().splitlines() if l.strip() in ('true','false')]
assert len(vals)==len(cases), (len(vals), len(cases))
bad = [(i,c[3],v) for i,(c,v) in enumerate(zip(cases,vals)) if c[3]!=v]
print(f"differential: {len(cases)} cases, python-accept {sum(c[3] for c in cases)}, mismatches {len(bad)} {bad[:5]}")
