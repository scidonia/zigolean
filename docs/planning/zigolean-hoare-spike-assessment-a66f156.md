# Zigolean assessment · measuring the benefit of Hoare triples and separation logic

**Decision, 8 December 2026.** Start a bounded experiment on the existing JSON writer and entry-buffer proofs. They offer a straight-line program, two inductive buffer clients, and visible repetition. S3 can continue independently. A reduction percentage is an output of the experiment. The repository currently supplies the baseline and a proposed logic.

## Current repository

Reviewed main at `a66f156`, 25 commits ahead of the previous handoff at `a478f70`.

| Area | Finding at this revision |
|---|---|
| Entry point | The candidate exports the public Lean symbol from Zig. Staging, entry emission, classifier masks, UTF-8 checking, and several helpers have moved into Zig. S3 is marked active. The link verifier still requires exactly two residual parser C objects, `tape_native.o` and `escape_candidate.o`. The timing script records the candidate/baseline ratio and explicitly treats 1.10 as a reference threshold for this early measurement. |
| Entry-buffer proof | A1 establishes a representation and consumer facts. I1 relates the modeled published positions and eight sentinels to production mask words under `MaskWords`. Its per-index guarantee stops at `K_m + 8`. Physical stores by the linked emitter, equality of the compiled cursor with the modeled count, and the walk's cursor invariant remain distinct obligations. |
| Whole-document safety | N1 supplies a 49-row inventory and a partial theorem, `jsonAccessSafe_of_premises`. The matrix counts 18 proved rows, 5 conditional, 11 modeled-only, 10 opaque native, 4 untested, and 1 for a disjoint configuration. Rows have different weights. |
| Proof infrastructure | `SourceTotalCorrect`, operational sequence/branch/loop rules, `HeapFrame`, `ElemDisjoint`, and read/write facts already exist. The Hoare plan marks itself proposed. The named `Theory/Hoare/Triple.lean` module is absent on this pin. The coverage theorem named `jsonAccessSafe_separation` concerns the limits of modeled coverage. It does not implement separating conjunction. |

[Work graph](https://github.com/scidonia/zigolean/blob/a66f156/docs/planning/two-stream-dag.mmd) · [Link verifier](https://github.com/scidonia/zigolean/blob/a66f156/Zigolean/ReleaseFast/Differential/checks/verify-zig-entry.sh) · [Production proof](https://github.com/scidonia/zigolean/blob/a66f156/Zigolean/ParserProof/Compiled/Production.lean) · [Coverage matrix](https://github.com/scidonia/zigolean/blob/a66f156/docs/planning/json-access-coverage-matrix.md) · [Hoare plan](https://github.com/scidonia/zigolean/blob/a66f156/docs/planning/hoare-separation-plan.md)

## What can already be measured

These are counts of authored proof-body lines at the pin. Count nonblank, noncomment lines following the declaration's `:= by`, including a tactic on the same line if present. Exclude the statement, documentation and tests. The selected figures are samples. They do not measure the transitive proof dependency closure or the size of kernel terms.

| Existing proof | Body lines | What the comparison can show |
|---|---:|---|
| `pushRec_correct` | 190 | Cost of composing two writes, retaining the tape prefix and count facts, and constructing the source execution. |
| `pushRec_total_correct` | 4 | Public wrapper. Trace its dependencies to measure any actual change. |
| `writeEntries_spec` | 85 | Repeated entry writes, values, extent, write permissions and frame. Useful for developing the spatial rules. |
| `writeSentinels_spec` | 85 | Repeated equal-word writes, preservation of earlier slots and a suballocation frame. Reserve this as a second client. |
| `emitted_producer_consumer` | 3 | Integration already composes compactly at this level. Count the proofs it depends on. |
| `bodyRun_nonzero`, `bodyRun_zero`, `packNonzero_correct` | 173 + 86 + 203 | Optional separate control for loops and total correctness on the base machine. Exclude it from the JSON subtotal. |

Across `PushRecProof.lean` and `Compiled/Entries.lean`, 32 same-named theorem bodies match after removing comments, blank lines, and leading/trailing line whitespace. One copy accounts for 315 body lines. For 29 of those pairs, the declaration headers also match after normalizing whitespace and visibility, accounting for 300 body lines. This is a concrete opportunity to extract common lemmas. Extraction still needs to check implicit namespace dependencies, visibility and call sites. It establishes a strong control for the experiment.

[Writer proof](https://github.com/scidonia/zigolean/blob/a66f156/Zigolean/Writer/PushRecProof.lean#L1082) · [Entry and sentinel proofs](https://github.com/scidonia/zigolean/blob/a66f156/Zigolean/ParserProof/Compiled/Entries.lean#L1054) · [PackNonzero](https://github.com/scidonia/zigolean/blob/a66f156/Zigolean/Theory/Source/PackNonzero.lean#L184)

## One design change before implementing the plan

The proposed function-level triple quantifies over `Config` and ends in a returned value. The actual pack proof returns a value. The JSON writer proves `SSteps` to `.done`, then transports that execution to `ESteps`. Statement sequencing also needs the intermediate locals and heap, which the function postcondition hides. An empty-stack, return-only triple would measure the wrong interface on the first JSON client.

Start with a statement rule that supports fallthrough with locals and heap, and preserves early return where relevant. It can be continuation-indexed or use explicit outcome posts. Derive a function triple as a corollary. Keep the existing writer source-to-core simulation. For the entry buffer, whose producers in Lean are recursive functions returning an effectful result, prove spatial read/write and iteration rules directly over their existing heap operations. Share those rules across clients. Charge any machine-specific adapter to the experiment.

For the frame rule, prove locality with a disjoint range **within the same allocation**. The pre-existing whole-allocation `FramePreserved` cannot express a prefix surviving a write to its suffix. Existing `HeapFrame` describes preservation of bytes and initialization bits outside a footprint. Accesses may additionally require liveness, extents and permissions. Include the relevant preservation side conditions. An overlap example should show why disjointness is necessary.

[Base contracts](https://github.com/scidonia/zigolean/blob/a66f156/Zigolean/Theory/Source/Basic.lean#L25) · [Statement sequencing](https://github.com/scidonia/zigolean/blob/a66f156/Zigolean/Theory/Source/Rules.lean#L36) · [Writer frame](https://github.com/scidonia/zigolean/blob/a66f156/Zigolean/Writer/PushRecDefs.lean#L12)

## Experiment and decision rule

1. **Freeze the targets and the baseline.** Keep identical Lean types for `pushRec_correct`, `writeEntries_spec` and `writeSentinels_spec`. Preserve the existing public corollaries. Export a manifest starting from the named targets, following project-owned proof dependencies and counting shared declarations once. Archive the toolchain, baseline build, and axiom reports. Keep `MaskWords` and every other assumption at its existing scope.
2. **Measure ordinary reuse.** Move equivalent byte-store, initialization and frame lemmas to a common module and re-run the targets. Keep the existing operational proofs. This measures the cheap refactor and supplies a fair comparator.
3. **Measure triples alone on the writer.** Give the two stores and their sequence local contracts. Retain the same spatial facts as in step 2. Re-prove the existing theorem, including its frame, tape prefix, count, and normal completion. Continue to derive the public result and no-fault corollary through their existing statements.
4. **Measure the spatial rules.** Introduce the smallest points-to/range predicates and sound frame rule that handle the writer and `writeEntries_spec`. Freeze this interface. Apply it to the held-out `writeSentinels_spec`. Record every additional rule it needs. Its recursive function already composes computations, so attribute improvements here to spatial or iteration lemmas according to what the new proof actually uses.
5. **Account for the cost.** For each variant report client proof lines and normalized tokens, target-specific helpers, reusable framework including rule proofs and adapters, and the total unique proof dependency size relative to the same fixed foundations. Include new specifications/definitions as a separate cost. Report clean build and per-module elaboration time under the same Lean version as secondary metrics. Compare overlapping target closures by union. Audit that the new proofs do not import the old target proof, a theorem downstream of it, or a duplicate implementation of it.
6. **Decide on the refactor.** Report savings from extraction, additional savings attributable to triples, and additional savings attributable to spatial framing. For client costs, report the ratio and percentage against the immediately preceding variant. For whole-suite costs, include the framework once. If a framework costs F and the held-out client saves d lines at equal proof strength, the indicative break-even is ceil(F/d) similar clients for d > 0. Keep it a scenario until a second independent workload reproduces it. If ordinary extraction accounts for most of the improvement, adopt extraction. Expand the logic when the extra rules save appreciable work on the held-out client at an acceptable total cost.

**A successful spike ends with a measured answer, including a zero or negative result.** It does not require the complete H0–H6 framework, a new parser executable, or completion of S3. None of its source-size measurements alone establishes a percentage reduction in the whole JSON correctness proof.

**Review scope.** I inspected the pinned source, theorem statements, build checks and repository records, and counted the existing proof bodies. I did not rebuild the parser or Lean proofs, or implement a competing proof in this review.
