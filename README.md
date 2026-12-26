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
- **Fast path: 0.38–0.39 s whole branch, ~26 MB RSS**
  (workspace VM; hard budget sub-second, measured per slice).
  6,000 clause-shaped VCs proved and certificate-verified in
  ~6–8 s.
- **Clause-text parser** (`--parse`, +0.49 s): 1,556/1,558 real
  clauses parse (2 failures are literal `...` placeholders),
  100% parse-print-parse roundtrip, 1,051 exact canonical print,
  1,531 equal modulo redundant parens/whitespace/ascii ops;
  remaining diffs are hex/octal literals and typed-comparison
  suffixes.
- **Deep mode** (`--deep`, opt-in, cached by component hash+GUID
  and cache version; 0.28 s cold, 0.06 s warm): helper unfolding
  (andb, clusterOk, charCount bounds, nth, z constants,
  IsPowerOfTwo case split) with polarity-correct arrow/iff/not
  DNF. Census: 908 clauses fully linear-encodable,
  232 linear+opaque, 416 opaque (mostly float fin_le, mod
  integrality, binders and structural predicates), 2 unparsed.
  Of 43 tier-C clauses, 14 become linear+opaque; structural
  predicates (ValidHeap, LookupFrom, HandleIsNode...) stay
  opaque, recorded not proved. Case truncation is reported
  opaque, never silently dropped.
- **Loop invariants** (`--invariants`, +0.22 s): 1,495 given
  invariants across 87 components (41 explicit measures), 100%
  parse, 1,322 fully linear, 170 linear+opaque, 3 opaque;
  1,311 single-case linear invariants checked for a certified
  contradiction, 0 inconsistent. No certificate means no
  contradiction found in the linear encoding, not a proof of
  satisfiability. Initiation/consecution needs MIR state
  mapping and remains full Rattle's gate.
- **Body VCs** (`--bodies`, opt-in, ~36 s): symbolic execution
  of the pure body fragment (lets/assign/if/match/bounded loops,
  min/max/clamp, checked/saturating/wrapping arithmetic,
  div/mod/shift, casts, struct/tuple/array lengths, sibling-call
  inlining to depth 4) against real contracts. On `rattle-1.1`:
  1,025 functions with contracts; 107 checked symbolically,
  480 body-unsupported, 436 contract-opaque, 2 timeout
  (`fat32-write/lfn_checksum`, `imdct-fft/fft_smooth`, 8 s
  per-function budget); **385 VCs proved, 47 unproved** across
  24 functions; 58,213 concrete counterexample environments
  evaluated (also for symbolically unsupported/opaque bodies),
  **0 concrete findings**; 11 ensures tautologies. Unproved is
  not a bug: no concrete counterexample was found for them.
  Contract consistency: no vacuous requires or impossible
  contract found, including relaxed float/binder checks.
  Invariant extra: 1,323/1,495 invariants all-case
  inconsistency-checked, 0 inconsistent; measure ≥ 0 proved
  19/41, unproved 21, opaque 1. Initiation/consecution still
  needs MIR state mapping.
- **Verifier theorem machine-checked in Lean 4** (`proof/lean/`,
  no `sorry`; axioms are the standard Lean three): if the
  trusted verifier accepts Farkas multipliers, every environment
  satisfying the hypotheses satisfies the goal, strictness
  included. See PROOF.md.
- **Encoder tested, not proved**: clause-to-linear encoding is
  differentially tested against an independent spec evaluator
  (3,795 seeded environment cases, `tests/test_encode.py`).
- **Known gaps**: parser/encoder/deep unfolding/body VC
  generation are tested, not proved; Python `trusted.py` is
  differentially tested against the Lean model, not
  refinement-proved; structural tier-C predicates, float/heap
  bodies and invariant consecution remain Rattle's gate.
  Tests: 58 unit + 5 proof.

## Run

```
python3 check.py [path-to-lenaos-rattle] [--parse] [--deep] [--invariants] [--bodies]
python3 bench.py
python3 -m unittest discover -s tests
```

Design: DESIGN.md · Proof status: PROOF.md

## Licence

MIT — see LICENSE.
