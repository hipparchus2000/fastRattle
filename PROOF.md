# Proving fastRattleCheck — design and first slice

Jeff, 26 Dec 2026: "we could formally prove fastRattleCheck."
Status labels are exact: **proved** = machine-checked; **tested** =
executable spec/property tests; **argued** = human proof below, not
machine-checked. Nothing here is published or claimed publicly.
fastRattleCheck does not replace Rattle; full Rattle/AnTT remains gate.

## Route chosen / machine-checked slice (26 Dec 2026)
Lean 4.37.1 installed via elan under `~/workspace/.elan` (durable,
not system-wide; Lake 5.0.0-src+6be762c). No Mathlib: core `Rat`
only. `proof/lean/FastRattleCheck.lean` (277 lines) models
`trusted.py` (dense coefficient lists; coefficient equality up to
zero-padding bridges Python's sparse dicts) and **proves**
`verify_sound`: verifier accepts Farkas multipliers => every
environment satisfying all hypotheses satisfies the goal,
strictness included. `lake build` clean (module 2.0 s);
`#print axioms verify_sound` = [propext, Classical.choice,
Quot.sound] — standard Lean axioms, no sorryAx.
Differential: `proof/differential.py`, 300 seeded random cases,
95 Python-accepted, **0 mismatches** Python trusted.py vs Lean
Bool mirror of verify. This caught and fixed a real model gap
(trailing-zero coefficients) before passing.
Proved = the Lean model of the verifier. Python trusted.py itself
is differentially tested against that model, not extracted/proved;
encoder faithfulness remains trusted-for-meaning (below).

## Trusted base (minimised this slice)
Trusted, in order:
1. `rattle_light/trusted.py` — 33 lines incl. docstring, imports
   `fractions` only. Extracted from kernel.py this slice; prover,
   classifier, vcgen, rust_scan share no code with it.
2. Python `fractions.Fraction` exact rational arithmetic and the
   Python interpreter/runtime itself.
3. The *encoding*: whoever builds `Lin` objects (coeffs/const/strict)
   from source clauses. If encoding misstates the clause, a valid
   certificate proves the wrong statement. Parser/encoder is
   therefore trusted-for-meaning even though untrusted-for-search.
   Mitigation landed 26 Dec 2026 (tested, not proved): explicit
   encoder `rattle_light/encode.py` (clause AST -> conjunction of
   Lin forms; cmp incl. ==, and, bool, enum_eq, result_is,
   length, helper unfolding z_le/z_in/z_pos_in/z_between with
   semantics copied from Rattle specs/Lib.antt definitions;
   domain forms for len/bool/enum/result; !=/or/implies raise
   UnsupportedClause, never weakened) plus differential tests
   `tests/test_encode.py` vs an independent spec evaluator sharing
   no code with encoder/vcgen/kernel: 8 tests, 3,795 seeded
   environment cases (boundary limit-1/limit/limit+1, ~3 random
   in range, 2 above, 2 below), strict/non-strict, arithmetic,
   length, bool/enum/result, helpers, conjunction, honest
   unsupported, and the pre-existing vcgen.cmp_lin path. All pass;
   mutation checks (strict flip, z_pos_in bound 1->0, dropped
   length domain) are each caught. No encoder bug found in
   pre-existing vcgen.cmp_lin/expr_lin; trusted.py untouched.
   Update 26 Dec 2026 close-up: .rt clause-text parser built
   (`parser.py`), canonical-print diffed over all 1,558 real
   clauses: 1,556 parse, 100% roundtrip, 1,532 canon-equal modulo
   parens/whitespace/ascii ops (diffs: hex, typed-cmp suffix).
   Deep unfolding (andb/clusterOk/charCount-bounds/nth/z-const/
   IsPowerOfTwo) differential-tested vs spec definitions,
   mutation-checked. Mod is opaque in deep mode (rational
   quotient does not model integer remainder). Parser+encoder+
   deep+body VC generation remain tested, not proved; eventually
   prove against .rt grammar. Body-checker certificates are
   re-checked by `verify_cert`; concrete counterexamples are
   evaluated exactly and reported with their environment.
4. Hardware/OS/compiler under Python (standard, unexamined).

Untrusted: Fourier–Motzkin prover (`kernel.prove`), classifier,
vcgen, cache, bench, all search heuristics. Bugs there can cause
honest failure or wasted time, not false acceptance — provided
`verify_cert` is sound and encoding is faithful.

## Soundness theorem (statement)
Definitions: a form F = (coeffs, const, strict) denotes, under
environment ρ : Var → ℚ,  ⟦F⟧ρ = Σ_v coeffs[v]·ρ(v) + const,
satisfied iff ⟦F⟧ρ < 0 (strict) or ⟦F⟧ρ ≤ 0 (non-strict).

**Theorem (verifier soundness).** For all hypotheses H₁..Hₙ, goal G,
multipliers m₁..mₙ ∈ ℚ: if `verify_cert(H, G, m) = True` then for
every ρ, (∀i, Hᵢ satisfied by ρ) ⇒ G satisfied by ρ.

**Human proof (argued; machine-checked version in proof/lean/).** Acceptance gives:
(a) mᵢ ≥ 0; (b) Σᵢ mᵢ·coeffs(Hᵢ) = coeffs(G) coefficientwise;
(c) slack s := Σᵢ mᵢ·const(Hᵢ) − const(G) satisfies s ≥ 0, and if G
strict then s > 0 or some strict Hᵢ has mᵢ > 0.
Fix ρ satisfying all Hᵢ. By (b), ⟦G⟧ρ = Σᵢ mᵢ·⟦Hᵢ⟧ρ − s.
Each mᵢ·⟦Hᵢ⟧ρ ≤ 0 (mᵢ ≥ 0, ⟦Hᵢ⟧ρ ≤ 0), and < 0 for any strict
Hᵢ with mᵢ > 0. Hence ⟦G⟧ρ ≤ −s ≤ 0: G non-strict satisfied.
If G strict: either s > 0 giving ⟦G⟧ρ ≤ −s < 0, or a strict term
makes the sum < 0 and s ≥ 0, again ⟦G⟧ρ < 0. ∎
Rational arithmetic correctness is assumed from `Fraction`
(exact, arbitrary precision; no rounding anywhere in trusted path).

## What is NOT proved / not claimed
- Frontend source→MIR (Rattle's own trusted gap, inherited).
- vcgen completeness or correctness: VCs may be missing/wrong;
  unproved VCs are reported, never dropped (tested behaviour).
- Classifier coverage: tier A/B/C percentages are census counts,
  not proof that tier A/B clauses are dischargeable.
- Prover completeness: FM with 1,200-row bound may return None on
  true goals. Soundness does not need completeness.
- Encoder/parser faithfulness (see trusted base item 3) —
  differentially tested and whole-tree diffed, not proved.
- Float clauses beyond bounds, heap shape, loop invariants,
  termination, crypto: outside kernel fragment entirely.
- Python/Fraction/OS/hardware correctness.

## Delivered this slice (tested, exact basis)
- `rattle_light/trusted.py`: standalone verifier; kernel imports it.
  Existing suite: 11 tests OK after extraction.
- `proof/spec.py`: independent executable specification (direct
  evaluation semantics, no shared helpers with trusted.py).
- `proof/test_proof.py`: 5 tests OK (3.0 s):
  - trusted ≡ spec on 3,000 seeded random cases (incl. negative
    multipliers, strict forms, 0–4 hyps);
  - soundness sampling: >50 accepted certs, 50 envs each, no
    counterexample (sampling, not proof);
  - forged mutations rejected (wrong/negative/missing/extra/half
    multipliers);
  - strictness edges incl. zero-multiplier strict hyp not counting;
  - empty-hypothesis cases.

## Roadmap
1. DONE 26 Dec 2026: Lean 4.37.1, theorem machine-checked,
   differential 300 cases 0 mismatches. Next refinement: extract
   verifier from Lean or prove Python refinement, removing the
   differential-testing gap.
2. Encoder: differential-tested 26 Dec 2026 (above). Next:
   .rt clause-text parser to clause AST + canonical-print
   diffing vs Rattle; then prove encoder against .rt grammar.
3. vcgen: prove generated VCs imply contract (per-construct lemmas),
   or keep vcgen untrusted by emitting certificates checkable
   against the original clause encoding.
4. Only then consider any public claim, with Jeff approval.

## Deep extension (1 Jan 2027): proof implications
The Lean-checked verifier theorem is unchanged and still
covers exactly what it covered: Farkas certificate checking
over rational linear forms. The new --deep encodings
(float bounds, div/mod, uninterpreted abstraction) are
encoder-side relaxations, tested not proved, and are
inconsistency-sound by construction argument only: each
relaxed form is implied by the original clause, so a
certified contradiction of the relaxation is a real
contradiction. They are never used to prove goals.
Constructor/enum coding and negated tags are exact
abstractions, also tested not proved. Proving the encoder
(including these) against the .rt grammar remains roadmap
item 2; until then encoder faithfulness is trusted-for-
meaning with differential tests, as above.
