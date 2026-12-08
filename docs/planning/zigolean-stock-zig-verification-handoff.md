# Zigolean handoff — Prove the Zig source and build with stock Zig

**3 December 2026 · First milestone: the JSON tape writer**

Use the pinned stock Zig compiler for delivery. Prove total correctness of the actual Zig source against Zigolean’s semantics in Lean. Differentially test the semantics against the stock compiler on the same defined inputs. This lets parser proofs survive changes in generated LLVM without requiring a new manual proof of every optimized body.

Starting points are Zigolean’s pointer and call semantics at `b112bc8` and the measured JSON walk at Lean-LLVM `89250da`. The latter contains the nested-document performance fix. Before implementing, confirm the current scored source and pin the files, build options and linked helpers used for the milestone. [Zigolean simulation](https://github.com/scidonia/zigolean/blob/b112bc8/Zigolean/JsonSurface/DenoteExt/Simulation.lean#L466) · [Measured Zig walk](https://github.com/scidonia/lean-llvm/blob/89250da/kernel/json/zig/walk.zig#L425)

## What we trust and what we prove

| Layer | Evidence |
|---|---|
| Source correctness | Lean proves termination, normal return and the specified effects for every state satisfying the function’s precondition. The theorem names the function obtained from the pinned source. |
| Surface and core agreement | Check that the actual source elaborates. Use the surface-to-core simulation for its admitted constructs. State the function’s contract independently of the elaborator. |
| Semantic fidelity | Execute the same source and inputs through Zigolean and pinned stock Zig. Compare observable results. Passing tests provide evidence for model fidelity on the tested cases. The modeled fragment’s agreement with the intended Zig semantics remains part of the trust boundary when applying the proof to native execution. |
| Native delivery | Assume stock Zig preserves the intended source semantics for defined executions at the pinned target and build mode. Record ABI and linked extern contracts as applicable, and identify the binary built from the pinned source and configuration. |

## First implementation ticket — `pushRec` and two callers

Use the real `pushRec` body. It stores a packed `u64` at the current record index and increments the count through `*u64`. Begin with the opening-object path in `valueAtToken` and a close- or separator-emitting path in `objectLoop`. Prove the local obligations at the two call sites before attempting the complete recursive parser proof. Because the helper is inline, bind the source-level contract to the callable source body and confirm that the tested harness includes that same body from the pinned file. [Writer and opening-token paths](https://github.com/scidonia/lean-llvm/blob/89250da/kernel/json/zig/walk.zig#L425) · [Object-loop writes](https://github.com/scidonia/lean-llvm/blob/89250da/kernel/json/zig/walk.zig#L505)

**Precondition.** The count cell holds `k` and is valid, initialized and writable. The tape has capacity for a write at `k` and its initialized prefix represents `records`. The slot and count cell are valid, aligned and disjoint, and the count cell is disjoint from the prefix. The index cast and count increment are defined on the pinned target. The tag and offsets fit their packed fields. Any stronger span condition required by the abstract JSON tape, such as ordering and bounds relative to input length, comes from the caller.

**Postcondition.** The void call returns normally. The count cell holds `k + 1`. The initialized tape prefix represents `records ++ [record]`. The packed word encodes the supplied tag and offsets. All bytes outside the written slot and count cell are unchanged. State the record encoding in terms of the existing tape format, independently of the Zig expression that implements it.

Extend the admitted fragment where this source requires it. Confirm support for the void call and its return, the indexed word store, the mutable count dereference and the specific casts, shifts and bitwise operations. Keep the helper and caller obligations separate. The callers must establish room and field bounds from their own invariants and consume the writer’s postcondition without unfolding its implementation.

## Differential suite

- Feed equivalent initial allocations and scalar arguments to the Zigolean evaluator and a harness built with pinned stock Zig. Use the shipping target and optimization mode. A safety-enabled build can help diagnose mismatches.
- Compare the return outcome, count cell, exact initialized tape words, and untouched memory regions. Initialize explicit canaries in the test harness where frame preservation is checked. Compare pointers by allocation and offset if a later fixture exposes addresses.
- Cover an empty prefix, a nonzero starting count, the last writable slot, field boundaries and the actual tags and spans passed by both caller sites. Generate additional defined cases from the theorem’s precondition. Check that the harness catches a deliberately changed expected packed word or a changed frame byte.
- Check excluded cases such as capacity exhaustion or misalignment against the model’s precondition or fault behavior. Native equivalence tests should execute defined inputs. A ReleaseFast run outside the defined domain supplies no semantic oracle.
- Record source and harness hashes, compiler version, target, build mode, flags and any configuration values. Give each mismatch a reproducible input and the first differing observation.

## Acceptance and follow-through

Land the generic Lean contract for the pinned writer, two local caller proofs that use it, and a reproducible differential run against stock Zig. Then extend the same pattern to the parser phases and the linked externs they call. At parser level, prove both acceptance and rejection agreement with the Lean reference, preserve the public error and tape representation, and establish termination and memory safety for the covered entry. Re-run the existing performance comparison on the chosen shipping build. [Reference entry and contract](https://github.com/scidonia/lean-llvm/blob/89250da/LeanLLVM/JSON/Refinement/NativeEntry.lean)

When only the backend changes, recheck semantic conformance and performance for the new build. Revisit the source proof when the source, semantics, build configuration relevant to those semantics, or a relied-on contract changes. The first ticket is a proposed proof and testing milestone. No new proof or differential run is claimed here.
