# Zigolean — current handoff

**5 December 2026 · branch `dag/zigolean-subset`**

This replaces the original lowered-LLVM handoff as the description of what is
actually proved today. The original design remains in
[`zig-theory-handoff.md`](../zig-theory-handoff.md); the active direction is in
[`zigolean-stock-zig-pivot.md`](zigolean-stock-zig-pivot.md).

## Status

The active goal — a Lean theory for the stock-Zig source used by the JSON
kernel, with a surface denotation covering the kernel's fragment and a verified
model of the parser — is complete for the stated domain. The certified-
compilation track (lowering, placement, loop budget, property transport, region
composition, native artifact) is **paused**, not deleted.

The parser result is conditional exactly where the Lean code says it is:

- **Agreement**: `accepts_iff`, `accept_tape`, `reject_class` over the covered
  entry domain, under an explicit `BodyOracle` hypothesis on string bodies.
- **Soundness**: an accepted run encodes a well-formed JSON value; `.invalid`
  rejection encodes none.
- **String bodies**: the ASCII bridge is proved; the raw-byte span domain and
  policy-scan bridge are proved, with raw model/reference divergences named.
- **Surface semantics**: kernel signatures and extern calls are denoted; signed
  `c_int` literals and comparisons cover the full 32-bit range, with the
  table-erasure identity that preserves positive-range behaviour.

The compiled bridge is partial by design: the model's first-`n` byte view, real
Stage-1 entry count and cursor are related to a pinned stage-2 ABI argument
record over a canonical flat memory (`stateRel_stage`, `stateRel_exists`). It is
not a relation to a compiled C object's memory and registers, and no theorem
relates it to the Zig compiler's lowering; that remainder is a named open
obligation with no inhabitant and no consumer.

The ReleaseFast result is recorded in
`Zigolean/ReleaseFast/Release/RELEASE.md`: a public-boundary theorem over the
derived staged entry, conditional on `StagedBodySafe`, `AdapterPre` and the
adapter reference replay, with the 50-row branch disposition table and the
assumption register. It is not a compiled-object, Zig-lowering, adapter-memory
or benchmark-entry claim.

## What to trust

| Area | Evidence |
| --- | --- |
| Parser model and agreement | `Zigolean/ParserProof/ModelFull`, `ReferenceFull/Agreement.lean` |
| Acceptance soundness | `Zigolean/ParserProof/Soundness/Tape.lean` |
| ASCII and raw string bodies | `Zigolean/ParserProof/StringBody`, `StringBytes` |
| Stage-1 entry model | `Zigolean/ParserProof/Stage1` |
| Extern contracts and consumption | `Zigolean/ParserProof/Externs`, `Consume`, `SourceModel` |
| Provenance and call identity | `Zigolean/ParserProof/Provenance` |
| Surface denotation | `Zigolean/JsonSurface/Denote`, `DenoteExt`, `DenoteKernel` |
| Signed `c_int` | `Zigolean/JsonSurface/DenoteSigned` |
| Writer demonstration | `Zigolean/JsonSurface/Writer`, `differential/` |
| Compiled ABI state | `Zigolean/ParserProof/Compiled/ABI.lean`, `Reachable.lean` |
| ReleaseFast release claim | `Zigolean/ReleaseFast/Release/RELEASE.md`, `Release/Claim.lean` |

Every landed module is `sorry`-free. The only permitted axioms are `propext`,
`Classical.choice` and `Quot.sound`; each module carries `#print axioms`
evidence for its public results.

## Build and checks

```bash
nix develop
lake build
bash tools/checks/z1-devshell.sh
bash tests/checks/z7-compare.sh
```

`z1` asserts the pins, the package override, the offline build with no fetch,
and the Lean/Zig versions. `z7` compares the Lean interpreter and the pinned
stock-Zig driver on the admitted fixtures and rejection classes.

The remote-host procedure is in [`README.md`](../README.md#remote-build). A
remote host needs either the archived flake closure or the same package cache;
it does not resolve GitHub dependencies.

## Known limits

- **`BodyOracle` is a hypothesis.** `BodyVerdictAt` is proved per span from
  `SpanOk`. A producer now exists from the explicit per-string-opening-entry
  class `RawBodySpan` (`RawSpanOk` plus an accepting raw scan): the theorem
  `bodyOracle_of_rawBodySpan` yields `BodyOracle`, while raw surrogate and
  noncharacter spans are proved outside that class and refute the unconditional
  form. No theorem composes `CoveredPre` alone into `BodyOracle`; agreement and
  soundness remain conditional.
- **Raw string bodies.** The raw policy-scan bridge is proved, but at the
  model/reference body level, raw surrogates and noncharacters are accepted by
  the model and refused by the reference. Those cases are named divergences,
  not claimed agreement.
- **Exact diagnostics.** On `TokenAligned`, `Diagnostics/Exact` proves the
  rejection reason and offset equal the pinned mapping, with three non-vacuous
  witnesses and the `quoteCtl` non-claim. Outside that domain the named
  divergences remain non-claims; no exact-diagnostic claim is made there.
- **Compiled bridge.** A `StateRel` to the stage-2 ABI argument record over a
  canonical flat memory is proved for the covered entry. There is no theorem
  relating that record or memory to a compiled C object, and none relating the
  source to the Zig compiler's lowering; `Compiled/Obligation.lean` states that
  remainder as an unproved parameter with no consumer.
- **Signed comparisons.** Untracked operands (arithmetic results, unbound call
  results) keep the kernel's unsigned comparison; the limited set is stated in
  `DenoteSigned/Limits.lean`.
- **Paused compilation track.** The lowering and source total-correctness
  results exist, but placement, loop budget, property transport, region
  composition and the native-artifact check are not continued.
- **ReleaseFast release claim is conditional.** The public-boundary theorem
  recorded in `Zigolean/ReleaseFast/Release/RELEASE.md` rests on
  `StagedBodySafe`, `AdapterPre` and the adapter reference replay; 9 of the 50
  pinned branches remain assumed (the raw-noncharacter policy rows, fast-num and
  the padded literal compare, the escape-list representation, the prefilter, and
  the adapter header/entry-selection rows), each with its source named in the
  branch table or the assumption register. The claim is not a compiled-object,
  Zig-lowering, adapter-memory or benchmark-entry result.

## Performance

Numbers exist only for the **native Lean-LLVM tape parser**, not for Lean-model
execution, and only as same-session ratios on one host. On the held-out corpus
the measured ratios are **0.910 vs simdjson 5.0.5** and **0.895 vs yyjson
0.13.0** (lower is faster); on the four synthetic shapes they are **0.718** and
**0.828**. `dense-1m` still loses to yyjson (1.279) and `unicode-32k` to
simdjson (1.105). Details, per-document rows and the session-drift caveat are in
Lean-LLVM’s `docs/json-competitor-remeasure.md`; Zigolean does not vendor that
measurement. Do not compare these ratios with absolute times from another
session or host.

## Sensible next work

1. **Extend the body-oracle producer.** The exact conditions are now stated as
   `RawBodySpan`; the open work is to show those conditions hold for the real
   kernel inputs, or to extend the class without admitting the raw
   surrogate/noncharacter cases. Treat those cases as divergences until the
   model and reference are reconciled.
2. **Extend exact diagnostics beyond `TokenAligned`.** The aligned domain is
   now proved. The remaining work is the per-row exclusion theorems for the
   named divergences and any widening of the domain that keeps the mapping
   true.
3. **Compiled-object correspondence.** The model-to-ABI-state relation is
   proved over a canonical flat memory. The remaining gap is a compiled C
   object's memory and register semantics, and, separately, the Zig compiler's
   lowering of the pinned source. `Compiled/Obligation.lean` states that
   remainder as an unproved parameter; it is a separate theorem, not a
   corollary.
4. **Package the consumer.** `ParserProof.Consumer` now records a reproducible
   differential on the pinned kernel path. The remaining work is packaging that
   differential into the actual consumer build and CI, with the same pinned
   source and observation record.
5. **Resume the compilation track** only with a new plan and a measured reason;
   Z10–Z14 are paused by decision, not failed.

## Change discipline

- `lake-manifest.json` is committed and `lake update` is refused by the dev
  shell; regenerate the manifest only from the pinned LeanLLVM source.
- Do not add `sorry`, `axiom`, `native_decide` or a substitute oracle to make a
  statement green.
- Keep the line-budget rules and the repository vocabulary: no workflow or
  run-state identifiers in source, comments or documentation.
- A proof result belongs to the revision it was built on. Re-run the build and
  the axiom census on the final bytes, not on an earlier snapshot.
