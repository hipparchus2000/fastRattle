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

## Timing comparison (added 27 Dec 2026)

fastRattle checks the contract clauses in about 0.4 seconds on
modest hardware. The full Rattle toolchain is heavy by
comparison: bootstrapping it takes roughly four to six hours on
twelve cores with 32 GB of RAM, a first logic and
standard-library proof check is about five minutes on twelve
cores, and the full test suite is about ninety minutes plus
another forty-five. The LenaOS/Rattle proof ran in rounds on a
rented sixteen-core server and cost about eighteen euros in
total compute. This is not a like-for-like replacement:
fastRattle catches most mistakes early, while the full Rattle
build remains the proof gate.

## Deep extension (1 Jan 2027, measured on rattle-1.1)

Jeff directed extending fastRattle to do more of what Rattle
does, optionally: default fast path unchanged, deeper work
only under the existing `--deep` flag (exactly `--deep`).
Gap analysis first: of 1,582 clauses (A 1023 / B 516 / C 43,
97.3% A+B, default ~0.4 s unloaded), deep mode was fully
linear on 925 (58.5%), linear+opaque 239, opaque 418. Opaque
residue was mostly float `fin_le` bounds (579 occurrences),
constructor/enum equality (224), binders (183), negations
(74), `fin_lt` (41) and mod (18).

`--deep` now additionally encodes float bounds over exact
`fin*` constants, constructor/enum/list equality coding,
negated `is_ok`/... tags, div/mod relaxation and
uninterpreted-function abstraction. Relaxations are labelled
per clause (`relaxations` census in the JSON) and are
inconsistency-sound only: a contradiction in the relaxed
encoding is real, satisfiability proves nothing, and goal
proving (`--bodies`) never uses them, so they cannot
manufacture a proof. Negated `fin_le` stays opaque (it is
x > y or NaN), as do binders and structural predicates.

Measured after: deep linear **1,330/1,582 (84.1%)**,
linear+opaque 206, opaque 46 (2.9%); exact fragment alone
(no relaxations) 974 linear, up from 925. Relaxation census:
float-bound 331 clauses, divmod 27, nonlinear-product 13,
uninterpreted-app 12. Deep runtime ~0.52-0.67 s cold,
~0.06-0.19 s warm cache (VM under load). Invariants:
1,339/1,502 linear, 1,327 inconsistency-checked, 0
inconsistent. Bodies: 386 VCs proved / 47 unproved, 0
concrete findings (58,670 environments). Tests: 71 unit +
5 proof at this slice. Full Rattle remains the gate; this
widens the inner loop, it does not replace proof.

Design: DESIGN.md · Proof status: PROOF.md

## Licence

MIT — see LICENSE.

## RustRattle (1 Jan 2027)

Contracts in Rust comments, same requires/ensures syntax as
Rattle, extracted and checked by fastRattle incl. `--deep`.
See RUSTRATTLE.md for syntax, GUID linking, coverage basis and
honest limits. Pilot on LenaOS 1.1: 4 functions, 11 clauses,
100% parsed, 0 findings, coverage 4/11,153 functions (0.04%).
Checker, not proof.

```
python3 check.py <rust-tree> --rust [--deep]
```
