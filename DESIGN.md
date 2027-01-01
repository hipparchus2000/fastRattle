# fastRattleCheck — fast inner-loop compiler/proof checker (design)

**Framing (Jeff, 26 Dec 2026): this does not replace Rattle. It allows
getting there sooner — a fast inner loop on modest hardware. The full
Rattle/AnTT proved build remains the gate. No publishing, no public
claims or comparisons, until there is evidence.**

## Why the full toolchain is heavy (recorded, docs/PLAN.md)
Rattle (Anthropic, research preview): no prebuilt binaries; bootstrap
4–6 h, 12 cores, 32 GiB RAM, x86-64+AVX2; running programs ~16 GiB;
first logic/stdlib proof check ~5 min on 12 cores; full tests
90+45 min, 100 GB disk. LenaOS-Rattle proof (124/124 components,
117/117 real excluding 7 re-export shims, 1,525 clauses by preflight
count) ran on a Hetzner CCX43: 16 cores / 61 GiB, rounds 5–37,
~€18 total compute. Contracts are AnTT `requires`/`ensures` over MIR;
source→MIR frontend is trusted, not proved. No clause was weakened.

## Key observation (measured on the real tree, 26 Dec 2026)
Extracting every `requires`/`ensures` clause from
`components/*/src/*.rt` gives **1,528 clauses** (preflight counts
1,525; 3-clause method difference, not investigated) across 117
components with clauses. Classification by discharge cost:

| Tier | Meaning | Clauses | % |
|---|---|---:|---:|
| A | no `specs.*`: linear int/bool/enum/`length` arithmetic, equality, implication | 970 | 63.5 |
| B | only unfoldable `specs.*`: `fin*` float bounds, `is_ok/is_err`, `z_le/z_in/z_pos_in/z_between`, `sub32`, `len`, max constants | 494 | 32.3 |
| C | structural `specs.*`: heap validity, lookup/scan relations, containment | 64 | 4.2 |

**A+B = 1,464/1,528 = 95.8% of clauses; 110/117 components (94.0%)
are entirely A/B.** No clause contains ∀/∃ symbols; 167 use binder
`(x : T) → …` form, mostly result-destructuring patterns.
So a checker for the A/B fragment plausibly covers ~90%+ — the
expensive generality of AnTT (dependent types, Mathlib-scale library)
is barely exercised by these contracts. Estimate, not yet proof:
tier membership shows the fragment, not that every VC from real code
bodies discharges in it (loops/invariants are the risk).

## Architecture
1. **Extractor/classifier** (`classify.py`) — clauses, tiers, GUID
   identity from `docs/GUID-INDEX.json`, content hash per component.
2. **VC generator** (`vcgen.py`) — weakest-precondition/symbolic
   execution for straight-line + branch code; compiler checks as VCs:
   array bounds, u32 overflow, clamp/assert. Loops need invariants:
   reuse contract clauses as loop invariants where present, else
   report uncovered (never silently skip).
3. **Untrusted prover** (`kernel.prove`) — Fourier–Motzkin over
   rationals with Farkas tracking, resource-bounded (row cap →
   honest failure). Later: interval/domain propagation first (cheap
   80%), FM/SMT only for residue; bit-blasting for fixed-width ops.
4. **Tiny trusted kernel** (`kernel.verify_cert`, ~20 lines) —
   re-checks Farkas certificates with plain rational arithmetic.
   Search bugs cannot create false proofs; only this verifier +
   VC-gen semantics are trusted. Certificates are small multiplier
   vectors, storable/diffable.
5. **Incremental cache** — component content hash + GUID; unchanged
   component + stored certificate = skip. Hashing all 124 components
   measured 1.1 s. Preflight (existing, 1,146-line linter) stays as
   the syntactic gate in front.
6. **Float tier B** — `fin*` unfolds to IEEE comparisons; discharge
   via float interval arithmetic with NaN semantics (fin_le false on
   NaN, as specs state), not rational FM.
7. **Enum/bool/result tags** — case split (bounded), `is_ok/is_err`
   as tag equality; `length` as opaque nat ≥ 0 with cons/snoc lemmas.

## Honest uncovered ~10% (tier C + hard parts of A/B)
- 64 tier-C clauses in 7 components: accessibility-state-machine,
  fat-read-path, fat32-write, html, image-merged, tlsf-allocator,
  x25519 (ValidHeap, ScanContains/LookupFrom, HandleIsNode, …).
- Loop invariants / termination, heap/shape properties, nonlinear
  arithmetic (multiplication of variables, e.g. bytes_per_cluster),
  division/modulo reasoning, float rounding proofs beyond bounds,
  crypto correctness (contracts bound inputs/outputs, not AES-ness;
  `aes` is a placeholder), host stubs/`#[unconfined]`, MIR semantics,
  codegen correctness. Full Rattle remains gate for all of these.
- Coverage basis warning: % of clauses ≠ % of difficulty or code;
  smallest-first sequencing already showed that. 90% target is
  clauses/components in the inner loop, labelled as such.

## Measured (this VM, 4 cores / ~8 GB; Pi 5 unmeasured)
- Classify full tree: 3.4 s, peak RSS 27 MB.
- Hash 124 components: 1.1 s.
- Kernel: 6,000 clause-shaped VCs (clamp+bounds+ensures) proved and
  certificate-verified in 7.6 s (~1.3 ms/VC), RSS 27 MB.
- Targets (estimates): full inner-loop pass minutes, <2 GB RAM,
  Pi 5/laptop; incremental changed-component pass seconds.

## Roadmap to 90%
1. Parser for real `.rt` clause + body subset (assign/branch/call
   with contracts as summaries); measure VC discharge rate per tier.
2. Float interval tier B; enum/tag case splits; length lemmas.
3. Loop invariants from clauses; nonlinear via bounded splitting.
4. Certificate store + GUID/hash cache wired to preflight `--changed`.
5. Differential validation: every light-proved component spot-checked
   against full Rattle proved build on server; disagreement = bug in
   light checker, Rattle wins. Only then consider any claim.

## Close-up slice (26 Dec 2026, measured on rattle-1.1 branch)
Baseline: 1,558 clauses, A1000/B494/C64 = 95.9% A+B, fast path
0.72 s first run (~0.40 s typical), 25 MB RSS.
1. **Parser** (`parser.py`): 1,556/1,558 clauses parse (2 literal
   `...` placeholders fail honestly), 100% roundtrip, canonical
   print diff census in README. +0.49 s opt-in (`--parse`).
2. **Helper unfolding**: andb/is_some/clusterOk/charCount/nth/
   z-constants moved B: B494->515, C64->43, **97.2% A+B**,
   fully-A/B components 116->119, tier-C components 7->4.
   Fast path unchanged 0.39-0.42 s (budget sub-second, held).
3. **Deep mode** (`deep.py`, `--deep`, cached hash+GUID):
   0.25 s cold / 0.06 s warm whole branch; slowest component
   0.014 s. Fully linear 912, linear+opaque 232, opaque 412.
   Tier C: 14/43 linear+opaque, 29 opaque structural.
   Certificates: linear forms only; opaque atoms recorded.
4. **Loop invariants** (`invariants.py`, `--invariants`):
   1,495 given invariants/87 components, 41 measures, 100%
   parse, 88.6% fully linear, 1,323 sat-checked, 0 inconsistent,
   +0.23 s. Consecution/synthesis NOT done: needs MIR body
   semantics; invariants are given, never invented here.
Tests then: 29 unit + 5 proof.

## Bug-hunt slice (26 Dec 2026, rattle-1.1)
Body-level VC generation (`rattle_light/bodycheck.py`, `--bodies`,
opt-in; fast path unchanged 0.38-0.39 s, ~26 MB): 1,025 contracted
functions, 107 symbolically checked, 480 body-unsupported,
436 contract-opaque, 2 timeout; 385 VCs proved / 47 unproved;
58,213 concrete environments, 0 concrete contract findings.
Checker bugs found by fuzz/audit and fixed with regressions:
vacuous invariant inconsistency check (strict false goal),
deep arrow/iff/binder polarity, silent case truncation, mod/tag
encodings, helper arity crashes, z_between/andb domains, parser
lambda/numeral/app-head/field-0/octal, trusted duplicate
coefficients, encode truthiness/reserved names, vcgen equality,
classify helper allowlist, deep cache versioning, duplicate
invariant names collapsed in all-case check. Deep census after
fixes: 908 linear / 232 linear+opaque / 416 opaque / 2 unparsed.
Invariants: 1,322 linear / 170 linear+opaque / 3 opaque;
1,311 single-case and 1,323 all-case inconsistency checks,
0 inconsistent; measure >= 0 proved 19/41. Tests: 58 unit +
5 proof. LenaOS/Rattle source was not edited; suspected
placeholder/bug findings are reported to Jeff with proposed
fixes, not silently fixed.

## Deep extension slice (1 Jan 2027, measured)
Tier design: default classify (97.3% A+B of 1,582 clauses,
~0.4 s) unchanged; `--parse` census; `--deep` deep encoding
(cached); `--invariants`; `--bodies` body VCs (~60-80 s).
Highest-value gap was float bounds + constructor equality.
Implemented under `--deep` only, relaxations labelled and
inconsistency-sound only (goal proving keeps exact fragment):
fin_le/fin_lt/fin_eq linear bounds over exact fin constants
(NaN exclusion lost, negated fin stays opaque),
constructor/enum/list equality coding (exact), negated tag
helpers (exact), div/mod rational-quotient relaxation,
uninterpreted-function abstraction for unknown apps and
nonlinear products. Deep linear 925 -> 1,330 of 1,582
(58.5% -> 84.1%), opaque 418 -> 46; exact-only linear
925 -> 974. Residue: binders (universal, instantiation not
counted as coverage), negated float/structural predicates,
ValidHeap-class structural specs. Bodies regression caught
and fixed: constructor coding in goal proving dropped proved
VCs 385 -> 374 (symbolic bodies state enum equalities as
variable equalities), so coding is census/invariant-only;
after fix 386 proved / 47 unproved, 0 findings.
