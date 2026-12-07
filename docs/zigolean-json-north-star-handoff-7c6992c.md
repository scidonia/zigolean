# Zigolean JSON proof handoff

7 December 2026 · `dag/zigolean-subset` · Zigolean `7c6992c` · staging source `89250da` · JSON reference `dcfcb07`

## North Star and release decision

For every input and every permitted execution with sufficient resources, the public Zig entry `parseBytesNativeTape` must terminate at default limits. Every success must return a tape decoding to a value `v` satisfying `ValidDocument bs v`. Conversely, every such document within the input, depth and token limits must succeed and decode to that same value. The public API also promises ordered reference tokens, a buffer of exactly `16 + 8 * count` bytes on success, and the reference parser’s exact `ParseError` on refusal. Trust stock Zig compilation relative to the source semantics and use differential tests to check fidelity. [JSON model](https://github.com/scidonia/lean-llvm/blob/dcfcb07/LeanLLVM/JSON/Spec.lean#L471) · [Public target](https://github.com/scidonia/zigolean/blob/7c6992c/Zigolean/ReleaseFast/Public/Target.lean#L44)

**Hold the all-input correctness claim.** The public soundness, bounded completeness and exact-refusal corollaries now exist and reuse the reference proofs. All three require `ReleasePremises bs`. Lean proves that this bundle is false for a lone opening quote. Separately, the modeled staged walk terminates in at most `2 * n + 6` steps. The remaining work is to connect the actual source execution to the public result across all branches. [Corollaries](https://github.com/scidonia/zigolean/blob/7c6992c/Zigolean/ReleaseFast/Public/Composition.lean#L191) · [Termination](https://github.com/scidonia/zigolean/blob/7c6992c/Zigolean/ReleaseFast/Public/Composition.lean#L121) · [Counterexample](https://github.com/scidonia/zigolean/blob/7c6992c/Zigolean/ReleaseFast/Public/Composition.lean#L395)

## First merge — prove the prefilter used by the shipped parser

The pinned staging code computes `any_hi = !ascii_doc && tw_has_nonchar_byte(data, n)`. The helper checks whether the logical input contains byte `0xB7` or `0xBF`. Lean currently sets `producedRuntime.noncharHi` to the non-ASCII test itself. Consequently, its skip theorem covers only all-ASCII documents. The audit evaluated the Lean flag and compiled the pinned C helper on JSON `"é"` (bytes `22 C3 A9 22`). Lean selected scan and the source selected skip. This diagnoses a dispatch discrepancy. The example alone establishes nothing about the returned JSON value. [Lean runtime](https://github.com/scidonia/zigolean/blob/7c6992c/Zigolean/ReleaseFast/Public/Execution.lean#L167) · [Staging expression](https://github.com/scidonia/lean-llvm/blob/89250da/kernel/json/tape_flat.c#L512) · [Helper loop and tail](https://github.com/scidonia/lean-llvm/blob/89250da/kernel/json/tape_bodyscan.h#L62)

1. Define the byte predicate on the logical input. Relate the helper’s 32-byte blocks and scalar tail to membership of either candidate byte. Use that result in the produced runtime and dispatch proof.
2. Prove for arbitrary UTF-8 input that a raw encoded noncharacter in a source string body entails a candidate byte in the document. Use this implication to justify every actual skip. Candidate hits are permitted on ordinary text. Escaped noncharacters belong to the decoded-string policy path.
3. Rebuild `producedExecution_prefilterSound` and the public composition with the corrected runtime. **Merge when the source flag and modeled flag agree for arbitrary inputs and the public proof uses skip soundness for that flag.** Keep `"é"` as a regression for branch selection. [Current skip proof](https://github.com/scidonia/zigolean/blob/7c6992c/Zigolean/ReleaseFast/Public/Repaired.lean#L223)

## Close the five remaining premises

| Premise | Required proof and completion criterion |
| --- | --- |
| `term` | Use `stagedBodySpanBranch` at each opening the walk actually reads. In the delimited case continue with span evidence. In the unterminated case propagate refusal through the walk and public adapter under their actual error precedence. Remove the global “no unterminated read” hypothesis. |
| `utf8` | Derive the precise UTF-8 property the body consumer needs on the branch that uses it, from staging validation and the proved slice boundaries. Malformed strings must still be in the public theorem’s domain. |
| `utf8Refuses` | Show that staging’s bad-UTF-8 branch implies reference refusal. Reuse the public adapter’s replay proof to obtain the exact public error, including its offset. |
| `polRefines` | Prove that a reference-accepted document entering the actual policy arm is accepted by the modeled walk. Connect body-level policy decisions to the walk that consumes them, including the refusal path. |
| `write` | Derive the status from the source branch and the record words from the source writes. Use an invariant over arbitrary emitted indices, then relate the final count and allocation extent to the returned object of the same call. Keep machine representation and calling conventions explicit. |

The branch theorem already handles both ways an opening can end. Its present consumer uses `term` to discard the unterminated branch. Change that consumer. Likewise, `WriteObservation.status` currently equates the byte read from the native object with a function of `ModelAccepts`, and its `record` field already specifies each emitted word. Moving these statements into an ABI contract would still leave the parser behavior assumed. [Scan branch and consumer](https://github.com/scidonia/zigolean/blob/7c6992c/Zigolean/ReleaseFast/Body/ScanBranch.lean#L511) · [Five premises](https://github.com/scidonia/zigolean/blob/7c6992c/Zigolean/ReleaseFast/Public/Composition.lean#L97) · [Writer contract](https://github.com/scidonia/zigolean/blob/7c6992c/Zigolean/ReleaseFast/Public/StatusOutput.lean#L42)

## Evidence required for release

Publish the public soundness, bounded completeness and exact-refusal theorem types and their transitive axiom reports. Check that the proof covers all permitted resource-sufficient executions and that the source termination result transfers to the public entry under the stated compiler and runtime assumptions. No caller should have to supply a parser-specific fact about its own input, dispatch decision, status or returned records. For each intermediate merge, show which general theorem now supplies a previously assumed fact.

The review rebuilt the six changed Lean modules. Performance evidence remains tied to the measured V2 executable `69712c88…`: 45/45 pre-timing differential cases, 28/28 equality checks, and median Zig/C elapsed-time ratios of 1.003073 end to end and 0.948489 for the walk. Reuse those measurements for that executable. If the release executable changes, rerun the frozen differential and timings against its recorded hash. [V2 benchmark record](https://github.com/scidonia/zigolean/blob/7c6992c/Zigolean/ReleaseFast/Benchmark/RECORD-V2.md)
