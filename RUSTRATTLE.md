# RustRattle — contracts in Rust comments

Jeff, 1 Jan 2027. Name: **RustRattle**. Status: pilot built and
tested; checker, **not proof**. Full Rattle/AnTT remains the gate;
nothing here changes what is proved (LenaOS/Rattle 1.02 124/124,
1.1 unproved).

## Why

Contracts lived only in the Rattle translation. The Rust people
edit carried a GUID link, so changing Rust complained about
nothing until the expensive proof run, and fastRattle on the 1.1
Rust tree found no contracts to check (census only). RustRattle
puts the contract next to the function, in the same syntax.

## Syntax

```rust
// @contract guid=2550d7d9-3fb6-5a6a-9bb5-d3d5b28cbb09 component=cookies
// @requires { 0 <= domain_len }
// @requires { 0 <= host_len }
// @ensures { result ≡ 1 -> domain_len <= host_len }
fn domain_match(host: &str, domain: &str) -> bool { ... }
```

- Line comments immediately above a `fn` (doc comments and
  attributes may intervene). `@invariant { ... }` may appear in a
  body. Multi-line clauses continue on `//` lines until braces
  balance.
- Clause bodies are exactly Rattle clause syntax, parsed by the
  existing fastRattle parser: a clause copies verbatim between
  Rust comments and the `.rt` translation. ASCII operators
  (`<=`, `&&`, `->`) and unicode (`≤`, `×`, `→`, `≡`) both parse.
- Conventions: `result` is the return value (bool encoded 1/0);
  length variables are named `<arg>_len` until a typed binding
  layer exists; `specs.*` helpers keep their Rattle meaning.

## GUID link

`guid=` must equal the file's `LENAOS-LINK` guid and exist in
`docs/GUID-INDEX.json` with the same component name; mismatches
are findings, never silently accepted. Clause identity is
guid + function + `sha256(kind+body)[:12]`, the stable join key to
the Rattle side (Rattle clauses carry no per-clause GUID today).

## Checking

```
python3 check.py <rust-tree> --rust          # fast
python3 check.py <rust-tree> --rust --deep   # deep tier
```

- Default: extract, GUID validation, parse, tier A/B/C classify.
  Orphan blocks, malformed clauses and unparsed clauses are
  findings, never dropped or weakened.
- `--deep`: per-clause deep analysis (linear / linear+opaque /
  opaque), vacuous-requires detection (relaxed-unsat implies
  original unsat, so the finding is sound), and
  ensures-follows-from-requires-only warnings (exact fragment;
  a weak-contract smell, not a bug proof).
- Coverage figures always printed with basis: functions with
  contracts / total fn definitions (line-regex basis, excl.
  target/.git), clauses checked, parsed %, tier %, per top-level
  directory. Coverage of functions is not coverage of difficulty.

## Pilot (LenaOS 1.1 tree, 1 Jan 2027)

4 functions annotated (cookies `domain_match`, `path_match`;
ai-math `floor_f32`, `sqrt_f32`), 11 clauses, 100% parsed,
tiers A 6 / B 5, deep status linear 11/11, 0 findings.
Coverage: 4 / 11,153 functions = 0.04% (kernel 4 / 7,284 =
0.05%). That is the honest starting point: the mechanism works,
the annotation programme is the work.

## Honest limits / next slices

1. No body checking yet for Rust: clauses are checked for
   consistency and weakness, not against the function body.
   Symbolic execution of the Rust fragment (or lowering to the
   existing body VC machinery) is the big next slice.
2. No typed binding: `<arg>_len` etc. are conventions the
   checker cannot yet tie to the signature.
3. Annotation coverage 0.04%: prioritise by component GUID
   risk (crypto, fs, net parsers), generate candidate clauses
   from the Rattle side by GUID for human review, never
   auto-accept.
4. Parser/encoder tested, not proved (unchanged from fastRattle;
   Lean-checked part is the Farkas verifier only).
