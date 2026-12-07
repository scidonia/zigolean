# Zigolean — current handoff

**6 December 2026 · branch `dag/zigolean-subset`**

This replaces the original lowered-LLVM handoff as the description of what is
actually proved today. The original design remains in
[`zig-theory-handoff.md`](../zig-theory-handoff.md); the active direction is in
[`zigolean-stock-zig-pivot.md`](zigolean-stock-zig-pivot.md), and the active
release-decision handoff is
[`zigolean-json-proof-handoff-cd76e29.md`](zigolean-json-proof-handoff-cd76e29.md).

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
  policy-scan bridge are proved. At the model/reference body level, raw
  surrogates and noncharacters are still accepted by the model and refused by
  the reference; those model-level divergences remain named. The ReleaseFast
  policy milestone composes `policyFold` over the compiled policy arm, where the
  three raw-noncharacter cases are required differential agreements — an
  agreement of the composed exposure, not of `walkFull`.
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
`Zigolean/ReleaseFast/Release/RELEASE.md`. It states the `releaseClaim` bundle —
a public-boundary theorem over the derived staged entry, conditional on
`StagedBodySafe`, `AdapterPre` and the adapter reference replay, with the
50-row branch disposition table and the assumption register — and the repaired
public-entry theorem in `Zigolean/ReleaseFast/Public/Repaired.lean`.
`publicTarget_of_executionFacts` through
`allocationSufficientTarget_of_executionFacts` is conditional on the nine
universal `ExecutionFacts` hypotheses, with the per-execution form
`publicTargetAt_of_executionFacts`. `repairedTargetStatus` remains the
historical A6 scope string, superseded by the audit; the held-claim text below
is the release decision, not that constant's value. The audit module
`Zigolean/ReleaseFast/Public/ExecutionFactsCounterexample.lean` (built as
`Zigolean.ReleaseFast.Public.ExecutionFactsCounterexample`) proves
`noUniversalExecutionFacts`, `noUniversalCleanEvenWithAllocation` and
`noUniversalPrefilterEvenWithAllocation`.

The JSON proof North Star is termination, soundness and bounded completeness for the public entry.

> the all-input correctness claim is held: `publicTarget_of_executionFacts` is conditional on the nine universal `ExecutionFacts` hypotheses, and the universal `clean` and `prefilter` facts are refuted even with sufficient allocation by the lone quote and the quoted raw U+FDD0, so the conditional theorem is not usable as correctness

The per-input composition is `Zigolean/ReleaseFast/Public/Composition.lean`, which proves `publicTargetAt_of_releasePremises`: under `ReleasePremises bs`, `publicTargetAt bs` holds. `ReleasePremises` has one field, `image`: `image` is the writer/ABI object layout (`NativeObjectImage`); the scanning arm's reference-to-model direction is the theorem `producedPremises_polRefines`; the repaired walk's soundness is the proposition `WalkSound`, proved by `walkSound`, and `noncharBytes_pinnedWalk_aborted` records the raw U+FDD0 refusal. `utf8`, `term`, `prefilter` and `utf8Refuses` are discharged as theorems at every produced staging, not bundle fields. The bundle is conditional per input: the repaired `pinnedWalk` refuses the raw U+FDD0 document (`noncharBytes_pinnedWalk_aborted`), and the old staged-walk counterexample is historical. The all-input form is `publicTarget_of_realization : NativeObjectRealization → publicTarget`: `NativeObjectRealization` supplies the writer/ABI object image at every input, so `image` is the only remaining trust row and the result stays conditional on that assumption. The mathematical rows of the bundle are inhabited at `emptyBytes` (`releasePremises_residual_holds_at_empty`).

Soundness, refusal and bounded completeness are conditional on `ReleasePremises bs`; `producedExecution_terminates` covers the modeled produced execution. The repaired source walk's termination is the theorem `pinnedWalk_terminates`: at every staged payload of a permitted, resource-sufficient execution the repaired walk either takes the policy-abort exit (`PinnedWalkAborts`) or is the bounded model walk (`PinnedWalkBounded`), and `producedCall_returns` proves the produced source call returns at every input within the default input limit. That model/source termination is not compiled-entry termination: compiled-entry termination is the `ExternalAssumption.zigCompilerFidelity` trust row, not a theorem, because `CompilerProgressTransfer` is a hypothesis with no Lean witness and `nativeTapeRun` is opaque. `PublicBoundary.notAborted` is over `stagedWalk`, the model walk, so it does not contradict the separate `pinnedWalk` policy-abort exit.

The remaining work is the `image` writer/ABI trust row and the stock-compiler progress transfer (`CompilerProgressTransfer`).


The nine facts are separate hypotheses carried by the pin's `abiObjectLayout`,
`externContracts`, `nativeDecisionAgreement` and `adapterRefusalReplay`
assumptions; the five source-to-native obstacles are the safety register's
`BoundaryItem` rows; and the 18-line transitive axiom report is the census at
`Zigolean/ReleaseFast/Public/Repaired.lean:281-298`, whose lines report only
`propext`, `Classical.choice` and `Quot.sound`.
The earlier bridge `NativeEntryBridge` is uninhabited:
`Public/NativeBridgeCounterexample.lean` proves
`noNativeEntryBridge : ¬ NativeEntryBridge`, because on the empty input both
guards pass and the staging relation admits `.adapterNoMemory` while the
bridge's universal `noAlloc` field excludes it. `publicTarget_of_bridge` is
vacuous; that route is kept as history, the failure is in the bridge
specification rather than the executable, and the repaired theorem does not use
the bridge.
The benchmark and the executable differential are unaffected.

The record marks the raw-noncharacter policy milestone as progress: the
policy-arm refusal is modelled and exposed at the boundary
(`Policy.policyBodyFull_of_noncharacter`, `Policy.adapterOut_policyBodyFull`),
the per-entry clean-or-refuse split is derived from `StagedBodyClean` and the
named prefilter soundness, and the differential's three former raw-noncharacter
divergences are required agreements. The public source walk is `pinnedWalk`;
its raw U+FDD0 refusal is `noncharBytes_pinnedWalk_aborted`, and compiled
agreement is recorded through the image/status realization.

The record also carries the measured public entry: the V1 differential at 45
rows agree, 0 divergences (observation stream `1200f77f…`), with the V1
executable `7c1ac599…` recorded as provenance and its timing not measured; and
the V2 end-to-end measurement of the rebuilt candidate `69712c88…`, built from
a clean `87e66e1` checkout, whose 28-row equality gate passes with medians
`1.003073` (`1003073` ppm) end-to-end and `0.948489` (`948489` ppm) on the walk
gate.
Those are executable measurements of named artifacts, not theorems. The record
is not a compiled-object, Zig-lowering, adapter-memory or benchmark-entry
result.

## What to trust

| Area | Evidence |
| --- | --- |
| Parser model and agreement | `Zigolean/ParserProof/ModelFull`, `ReferenceFull/Agreement.lean` |
| Acceptance soundness | `Zigolean/ParserProof/Soundness/Tape.lean` |
| ASCII and raw string bodies | `Zigolean/ParserProof/StringBody`, `StringBytes` |
| Stage-1 entry model | `Zigolean/ParserProof/Stage1` |
| Extern contracts and consumption | `Zigolean/Externs`, `Zigolean/ParserProof/Consume`, `Zigolean/ParserProof/SourceModel` |
| Provenance and call identity | `Zigolean/ParserProof/Provenance` |
| Surface denotation | `Zigolean/JsonSurface/Denote`, `DenoteExt`, `DenoteKernel` |
| Signed `c_int` | `Zigolean/JsonSurface/DenoteSigned` |
| Writer demonstration | `Zigolean/JsonSurface/Writer`, `differential/` |
| Compiled ABI state | `Zigolean/ParserProof/Compiled/ABI.lean`, `Reachable.lean` |
| ReleaseFast release claim | `Zigolean/ReleaseFast/Release/RELEASE.md`, `Release/Claim.lean` |
| Repaired public target (conditional; two universal facts refuted) | `Zigolean/ReleaseFast/Public/Repaired.lean`, `Zigolean/ReleaseFast/Public/ExecutionFactsCounterexample.lean` |
| Per-input public target (`ReleasePremises bs`) | `Zigolean/ReleaseFast/Public/Composition.lean`, `publicTargetAt_of_releasePremises` |
| All-input public target (`NativeObjectRealization`) | `Zigolean/ReleaseFast/Public/RealizationWiring.lean`, `publicTarget_of_realization` |
| Bridge entry contracts (refuted history) | `Zigolean/ReleaseFast/Public/Entry.lean` |
| Public entry delivery bundle | `Zigolean/ReleaseFast/Public/Delivery.lean` |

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
- **Raw string bodies.** The raw policy-scan bridge is proved, and the
  ReleaseFast differential's composed `policyFold` exposure now agrees with the
  reference on the three raw-noncharacter cases (`invalid/noncharacter/{1,1,2}`).
  At the model/reference body level, raw surrogates and noncharacters are still
  accepted by the model's `walkFull` body step and refused by the reference. That
  old divergence is historical: the public source walk is `pinnedWalk`, which
  uses the policy-aware body step and proves the U+FDD0 refusal
  (`noncharBytes_pinnedWalk_aborted`).
- **Exact diagnostics.** On `TokenAligned`, `Diagnostics/Exact` proves the
  rejection reason and offset equal the pinned mapping, with three non-vacuous
  witnesses and the `quoteCtl` non-claim. Outside that domain the named
  divergences remain non-claims; no exact-diagnostic claim is made there. The
  policy arm's exposed refusal pair (`scanPath_refusal_exposed`,
  `PolicyRefusalBoundary`) is a separate boundary theorem, not a widening of
  `publicExactRejection`.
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
  pinned branches remain assumed (the walk body step and its policy
  scan/abort rows, fast-num and the padded literal compare, the escape-list
  representation, the prefilter, and the adapter header/entry-selection rows),
  each with its source named in the branch table or the assumption register. The
  public-entry claim is the separate repaired theorem in
  `Zigolean/ReleaseFast/Public/Repaired.lean`: it is conditional on the nine
  universal `ExecutionFacts` hypotheses, and `repairedTargetStatus` remains the historical
  A6 scope string, superseded by the audit; the held-claim sentence in this
  record is the release decision, not that constant's value. The universal
  `clean` and `prefilter` facts are refuted even with
  sufficient allocation by `noUniversalExecutionFacts`,
  `noUniversalCleanEvenWithAllocation` and
  `noUniversalPrefilterEvenWithAllocation` in
  `Zigolean/ReleaseFast/Public/ExecutionFactsCounterexample.lean`, so the
  all-input correctness claim is held and the conditional theorem is not usable
  as correctness. The per-input composition
  `publicTargetAt_of_releasePremises` in
  `Zigolean/ReleaseFast/Public/Composition.lean` states the result per input
  under the one `ReleasePremises` field `image`; the all-input form is
  `publicTarget_of_realization : NativeObjectRealization → publicTarget`,
  conditional on the `NativeObjectRealization` writer/ABI assumption.
  The earlier bridge `NativeEntryBridge` is uninhabited
  (`noNativeEntryBridge`), so `publicTarget_of_bridge` is vacuous; that route
  is history, not the current claim. The policy milestone removes the three raw-noncharacter
  cases from the differential divergence list. The old model body step ran
  `stringCoreFull`; the public source walk is `pinnedWalk`, which runs the
  policy-aware body step and records the U+FDD0 refusal
  (`noncharBytes_pinnedWalk_aborted`). The V1
  public-entry differential (45/0) and the V2 measurement of the rebuilt
  candidate `69712c88…` are executable observations on one lane and one pinned
  source, not theorems. The remaining premise owners are E2 (staging, body and
  walk wiring), E3 (adapter exposure, replay, safety and the compiled bridge),
  and V2 (re-measurement at the tag revision). The claim is not a
  compiled-object, Zig-lowering, adapter-memory or benchmark-entry result.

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

1. **Remaining residuals.** The per-input composition
   `publicTargetAt_of_releasePremises` under `ReleasePremises` is the per-input
   public result, and `publicTarget_of_realization : NativeObjectRealization →
   publicTarget` is its all-input form under the writer/ABI realization. The
   remaining work is the `image` realization and the stock-compiler progress
   transfer (`CompilerProgressTransfer`).
2. **Carry the abstract public-boundary premises (E2).** The per-input
   composition discharges the per-body UTF-8, prefilter, body-branch and
   bad-UTF-8 refusal rows at every produced staging. The separate public-boundary
   claim still names its abstract `StagedBodySafe` premise, `AdapterPre` and the
   adapter replay for arbitrary staged entries; deriving that premise from the
   entry for the abstract boundary is the remaining work there. The old
   `walkFull` body-step divergence is historical; the public source walk is
   `pinnedWalk`.
3. **Extend exact diagnostics beyond `TokenAligned` (E3).** The aligned domain is
   now proved. The remaining work is the per-row exclusion theorems for the
   named divergences and any widening of the domain that keeps the mapping
   true. The policy arm's exposed refusal pair is a separate boundary theorem,
   not a widening of `publicExactRejection`.
4. **Compiled-object correspondence (E3).** The model-to-ABI-state relation is
   proved over a canonical flat memory. The remaining gap is a compiled C
   object's memory and register semantics, and, separately, the Zig compiler's
   lowering of the pinned source. `Compiled/Obligation.lean` states that
   remainder as an unproved parameter; it is a separate theorem, not a
   corollary.
5. **Re-measure at the tag revision (V2).** The V1 differential and the V2
   end-to-end measurement are recorded for the named executables built from
   `87e66e1`. A rebuild at the tag revision is a separate measurement: do not
   assume the executable hash is unchanged, and do not reuse the recorded
   timings if it changes. The R7 numbers remain lane-scoped harness walk-arm
   observations, not a Zig-through-public-Lean-entry ratio.
6. **Package the consumer.** `ParserProof.Consumer` now records a reproducible
   differential on the pinned kernel path. The remaining work is packaging that
   differential into the actual consumer build and CI, with the same pinned
   source and observation record.
7. **Resume the compilation track** only with a new plan and a measured reason;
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
