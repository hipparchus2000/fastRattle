# fastRattleCheck

Fast inner-loop checker for LenaOS-Rattle contracts, in pure
Python 3 stdlib. **It does not replace Rattle: the full
Rattle/AnTT proved build remains the gate.** fastRattleCheck
exists to get to that gate sooner — cheap clause classification,
incremental caching, and certificate-checked linear arithmetic
in seconds on modest hardware.

## Status (26 Dec 2026, measured)

- On the LenaOS-Rattle `rattle-1.1` branch: **1,558 clauses,
  97.2% tier A+B** (A 1000 cheap linear/bool/enum/length,
  B 515 unfoldable spec helpers, C 43 structural; 119/123
  components entirely A/B). Coverage is percentage of clauses,
  not percentage of difficulty.
- **Fast path: 0.39–0.42 s whole branch, ~26 MB RSS**
  (workspace VM; hard budget sub-second, measured per slice).
  6,000 clause-shaped VCs proved and certificate-verified in
  ~6–8 s.
- **Clause-text parser** (`--parse`, +0.49 s): 1,556/1,558 real
  clauses parse (2 failures are literal `...` placeholders),
  100% parse-print-parse roundtrip, 1,041 exact canonical print,
  1,532 equal modulo redundant parens/whitespace/ascii ops;
  remaining diffs are hex literals and typed-comparison suffixes.
- **Deep mode** (`--deep`, opt-in, cached by component hash+GUID;
  0.25 s cold, 0.06 s warm): helper unfolding (andb, clusterOk,
  charCount bounds, nth, z constants, IsPowerOfTwo case split,
  mod equations). Census: 912 clauses fully linear-encodable,
  232 linear+opaque, 412 opaque (mostly float fin_le and
  enum/tag equalities), 2 unparsed. Of 43 tier-C clauses,
  14 become linear+opaque; structural predicates (ValidHeap,
  LookupFrom, HandleIsNode...) stay opaque, recorded not proved.
- **Loop invariants** (`--invariants`, +0.23 s): 1,495 given
  invariants across 87 components (41 explicit measures), 100%
  parse, 1,325 fully linear, 167 linear+opaque, 3 opaque;
  1,323 single-case linear invariants satisfiability-checked,
  0 contradictions. Initiation/consecution needs body semantics
  and remains full Rattle's gate.
- **Verifier theorem machine-checked in Lean 4** (`proof/lean/`,
  no `sorry`; axioms are the standard Lean three): if the
  trusted verifier accepts Farkas multipliers, every environment
  satisfying the hypotheses satisfies the goal, strictness
  included. See PROOF.md.
- **Encoder tested, not proved**: clause-to-linear encoding is
  differentially tested against an independent spec evaluator
  (3,795 seeded environment cases, `tests/test_encode.py`).
- **Known gaps**: parser/encoder/deep unfolding are tested, not
  proved; Python `trusted.py` is differentially tested against
  the Lean model, not refinement-proved; structural tier-C
  predicates and invariant consecution remain Rattle's gate.

## Run

```
python3 check.py [path-to-lenaos-rattle] [--parse] [--deep] [--invariants]
python3 bench.py
python3 -m unittest discover -s tests
```

Design: DESIGN.md · Proof status: PROOF.md

## Licence

MIT — see LICENSE.
