# Zigolean handoff — Prove and benchmark the public ReleaseFast entry

**6 December 2026 · Baseline** Zigolean `dag/zigolean-subset` at `87e66e1`, with the stock Zig walk pinned to Lean-LLVM `89250da`. Zigolean `main` is at `c34b4d3`.

**Run V2 and close its acceptance checks in parallel with proving the two native entry contracts.** The public executable works and the recorded V1 differential passes all 45 cases. The remaining proof task is to establish `NativeEntryContracts` for the pinned entry under its declared trust assumptions. Once those contracts are available, `publicTarget_of_native` gives the all-input public agreement theorem. [Public differential](https://github.com/scidonia/zigolean/blob/87e66e1/Zigolean/ReleaseFast/Differential/PUBLIC-RECORD.md) · [Output proof](https://github.com/scidonia/zigolean/blob/87e66e1/Zigolean/ReleaseFast/Public/Output.lean#L363)

## What landed

- **E2A and E2B** add the staging and walk relations. The walk relation accounts for the policy, no-policy and empty-escape arms, while carrying explicit entry premises. `walkFull` still uses the same body step on every arm. The modeled noncharacter policy refusal is available separately. [Walk relation](https://github.com/scidonia/zigolean/blob/87e66e1/Zigolean/ReleaseFast/Public/Walk.lean#L11)
- **E3** composes the public theorem from native status agreement and successful packed-output agreement. `deliveryRecord` packages that implication and records the relevant assumptions. The two contract fields still need evidence for the actual entry. [Delivery proof](https://github.com/scidonia/zigolean/blob/87e66e1/Zigolean/ReleaseFast/Public/Delivery.lean#L250)
- **V1** records **45 agreements and zero divergences** through `parseBytesNativeTape` with the pinned Zig build. It covers the raw-noncharacter cases, staging refusals, depth and input limits, and both fallback paths, with a synthetic producer control for the decode fallback. The record identifies the executable and flags. It is finite test evidence. [Public-entry results and controls](https://github.com/scidonia/zigolean/blob/87e66e1/Zigolean/ReleaseFast/Differential/PUBLIC-RECORD.md)

## Close the two entry contracts

Track this as a separate proof item. E3 proves the conditional composition. This item supplies `NativeEntryContracts` for the actual entry under the declared trust assumptions.

| Contract | Required evidence |
| --- | --- |
| `NativeEntryContracts.status` | For every input at the default limits, establish that the producer’s status is zero exactly when the reference accepts. Derive this from the actual staging and dispatch conditions, including early exits and the policy-arm refusal. Prove a fallback unreachable under the theorem’s assumptions or cover its outcome. Use the existing decoder and replay proof to obtain the exact public `ParseError`, including `.inputTooLong`. |
| `NativeEntryContracts.output` | For a reference success, establish that the native object has the exact header and `16 + 8 * count` extent and that its ordered words decode to the reference token list. Carry stage and walk initialization, capacity, bounds, termination and tape framing into the adapter argument. |

**First proof review.** Trace one ordinary success and the raw-noncharacter refusal through the pinned source path. Connect the policy body step to composed walk behavior, then show that the internal sink abort exposes the intended public refusal reason and source-byte offset. Use these traces to confirm the theorem interfaces before closing all arms. Check the final theorem’s dependencies and state the agreed stock Zig compiler assumption for defined executions, alongside any residual ABI, C, runtime, allocation and extern contracts. [Public target](https://github.com/scidonia/zigolean/blob/87e66e1/Zigolean/ReleaseFast/Public/Target.lean) · [Release boundary](https://github.com/scidonia/zigolean/blob/87e66e1/Zigolean/ReleaseFast/Release/RELEASE.md)

## V2 — Accept the public-entry benchmark

Measure the public Lean entry against guarded C on one host with identical output work. Freeze the corpus, aggregation rule and end-to-end gate before scoring. Record link selection, build flags, executable hashes and per-document and aggregate timings. The **0.957× C** median remains the walk baseline. The simdjson and yyjson figures compare different output work. [Walk benchmark](https://github.com/scidonia/zigolean/blob/87e66e1/Zigolean/ReleaseFast/Benchmark/RECORD.md) · [Competitor scope](https://github.com/scidonia/zigolean/blob/87e66e1/Zigolean/ReleaseFast/Benchmark/COMPETITORS.md)

The V2 review reports five acceptance gaps. The pushed subset tip checked for this revision is still `87e66e1`, so the V2 run, worker journal and review results must be checked in the working tree or run records. Close the following before accepting the V2 result.

| Gap | Acceptance evidence |
| --- | --- |
| **V1 versus rebuilt V2 executable** | Record the original V1 hash, the V2 candidate’s actual hash, the reason for the rebuild, the source and build configuration, and the link evidence that the measured public call reaches stock Zig. A changed hash gets its own identity. The measured V2 executable can become the release candidate after its own differential and timing evidence passes. Bind both results to that hash and record the guarded C comparator’s identity separately. |
| **Pre-timing differential artifact** | Track the V2 candidate’s own 45-case, zero-divergence pre-timing result. Include the case-level observations or a reproducible manifest pointing to tracked results, the summary, corpus identity, invocation, and exact candidate hash. Recover the original capture if it binds to that hash. If the required pre-timing evidence cannot be recovered, perform the differential and scored timing in order on the selected candidate. Preserve the previous numbers with their original run identity. |
| **Verifier control contract** | Reconcile the verifier with its advertised matrix. For the reported 20-mutation run, account for each required case and add or recover the no-op positive control. Each negative control must fail on its intended field, and the unchanged case must pass. Check the actual run against the declared matrix and retain the output. |
| **Worker and failed rebuild** | Replace the stale worker default with an explicit worker selection or the current valid default, and record the worker actually used. Journal the failed rebuild with the command, worker, failure and retry outcome. Identify which successful attempt produced the measured artifact. If a historical detail is unavailable, mark it as unknown in the journal. |
| **Review and sign-off** | Run the outstanding pass 1, pass 2 and planner sign-off using the project’s existing review procedure. Record each result against the reviewed candidate hash and evidence revision. Complete the reviews after the evidence changes, with prior findings either closed or explicitly dispositioned under the existing procedure. |

**V2 review bundle.** Bring the candidate identity and link evidence, the tracked pre-timing differential, timing and corpus manifests, verifier control results, the worker and retry journal, and the three review results together. A benchmark run can finish while proof work proceeds. Acceptance of that run requires the evidence and reviews above.

## V3 — Release sign-off

Publish the checked public-entry theorem and its assumption report alongside the link and build record. Reuse accepted V2 differential and timing results when V3 ships the same executable hash under the recorded configuration. If the release executable changes, rerun the public differential and final timings for the new hash. Update the README and any stale V1 status notes, then identify the revision to tag. [V2–V3 roadmap](https://github.com/scidonia/zigolean/blob/87e66e1/ROADMAP.md)

The proof priority and acceptance evidence are proposed in response to the V2 review. This handoff reflects the pushed source and the reported V2 findings. Lean, differential tests, verifier controls, review passes and benchmarks were not rerun here.
