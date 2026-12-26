# fastRattleCheck

Fast inner-loop checker for LenaOS-Rattle contracts, in pure
Python 3 stdlib. **It does not replace Rattle: the full
Rattle/AnTT proved build remains the gate.** fastRattleCheck
exists to get to that gate sooner — cheap clause classification,
incremental caching, and certificate-checked linear arithmetic
in seconds on modest hardware.

## Status (26 Dec 2026, measured)

- On the LenaOS-Rattle `rattle-1.1` branch: **1,558 clauses,
  95.9% tier A+B** (A 1000 cheap linear/bool/enum/length,
  B 494 unfoldable spec helpers, C 64 structural). Coverage is
  percentage of clauses, not percentage of difficulty; loop
  invariants in real bodies remain the unmeasured risk.
- Classify full Rattle tree: ~3 s, ~27 MB RSS (workspace VM).
  6,000 clause-shaped VCs proved and certificate-verified in
  ~6–8 s.
- **Verifier theorem machine-checked in Lean 4** (`proof/lean/`,
  no `sorry`; axioms are the standard Lean three): if the
  trusted verifier accepts Farkas multipliers, every environment
  satisfying the hypotheses satisfies the goal, strictness
  included. See PROOF.md.
- **Encoder tested, not proved**: clause-to-linear encoding is
  differentially tested against an independent spec evaluator
  (3,795 seeded environment cases, `tests/test_encode.py`).
- **Known gap**: the .rt clause-text parser is not built yet;
  that step remains trusted-for-meaning. Python `trusted.py`
  is differentially tested against the Lean model, not
  refinement-proved.

## Run

```
python3 check.py [path-to-lenaos-rattle]
python3 bench.py
python3 -m unittest discover -s tests
```

Design: DESIGN.md · Proof status: PROOF.md

## Licence

MIT — see LICENSE.
