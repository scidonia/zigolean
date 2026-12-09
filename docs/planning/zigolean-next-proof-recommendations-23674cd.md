# Zigolean · next proof recommendations

**9 December 2026 · main at `23674cd`.** Give the main workstream to the Zig entry’s returned-object proof. In parallel, complete the width-independent store law for the two clients already using specialized versions. The broad proof-refactor campaign has reached its recorded exit: five extractions removed 28 duplicate groups, and the two further triple-layer experiments were closed after measurement. [Refactor decision and verification](https://github.com/scidonia/zigolean/blob/23674cd/docs/planning/proof-refactor-candidates-dag.md)

## 1. Main workstream · derive the object image from the Zig entry

The public composition already exists. Its remaining premise has a precise type:

```lean
def NativeObjectRealization : Prop :=
  ∃ header offset : ByteArray → Nat,
    ∀ bs : ByteArray, nativeObject bs = sourceImage bs (header bs) (offset bs)
```

The two witnesses account for the unread high part of the status word and the offset word. The equality still fixes the low status byte, logical byte length, and every ordered record. Lean already proves these properties of `sourceImage`. The open work is to derive the image from the writes of the selected Zig entry. [Realization definition](https://github.com/scidonia/zigolean/blob/23674cd/Zigolean/ReleaseFast/Public/ImageRealization.lean) · [Public theorem](https://github.com/scidonia/zigolean/blob/23674cd/Zigolean/ReleaseFast/Public/RealizationWiring.lean)

1. **Start with one complete branch over arbitrary inputs.** Use the input-too-long return of `tape_native.zig`. From its actual guard and the allocator/ABI contract, show that the returned payload has length 16, word zero is the declared refusal status, and word one is the input length. Relate this branch to the corresponding `sourceImage`. This gives the team an end-to-end check of the source semantics, header stores and returned-object layout before taking on the walk.
2. **Prove the common return path once.** Given a valid producer result, show that the adapter writes the packed status and offset, retains exactly the emitted record words in order, and publishes length `16 + 8 * count`. Make the producer obligation an explicit intermediate theorem. Discharge it from the selected staging/walk/writer bodies for each reachable outcome. Distinguish the allocation’s physical capacity from the logical bytes visible to Lean.
3. **Account for executions that cannot return an object.** The Zig adapter invokes the Lean runtime OOM panic on its allocation-failure path. Check which existing resource/progress assumption excludes that execution from the returning-call claim. If the agreed assumptions permit it, report the incompatible branch and propose an explicit outcome or premise for review before changing the target.
4. **Compose at the agreed trust boundary.** State the correspondence from the pinned Zig source through compiler fidelity, symbol selection and the Lean runtime ABI to the opaque extern. Each remaining assumption should describe one of those boundaries. A premise asserting that the parser already returns `sourceImage` would simply restate the open obligation.

**Exit.** Deliver the general Lean declaration deriving `NativeObjectRealization` under the enumerated environmental assumptions, then apply `publicTarget_of_realization`. Record the exact source pin and axiom check. If blocked, identify the first missing semantic operation or supply a counterexample to the proposed statement. Corpus results can corroborate the source connection; they cannot inhabit this type. Whole-entry memory safety remains a separate claim with its own coverage obligations. [Selected Zig adapter](https://github.com/scidonia/zigolean/blob/23674cd/Zigolean/ReleaseFast/Export/tape_native.zig) · [Memory coverage](https://github.com/scidonia/zigolean/blob/23674cd/Zigolean/ParserProof/Compiled/Coverage.lean)

## 2. Parallel workstream · prove typed read-after-write once

The writer expands an eight-byte round trip and the entry-buffer client expands a four-byte one. Both clients already use the common disjoint-read law. The proposed companion law is:

```lean
theorem Ptr.read?_storeBytes_self
    (h : Heap) (p : PtrDesc) (i v : Nat)
    (writable : Ptr.writeFault? p h i = none)
    (fits : v < 2 ^ (8 * p.elem.bytes)) :
    Ptr.read? p (storeBytes h p i v) i = .ok v
```

Use the existing `bytesNat_add` split lemma to prove little-endian recovery modulo the element width, then use `fits` for exact recovery. Confirm the type against the supported pointer element kinds. Replace both specialized proof bodies, preserve their client-facing contracts, and count the new generic proof once when reporting the net cost. **Exit:** both real clients build from the same lower-level law, the whole build passes, and the axiom audit matches the baseline. This work can land independently of the entry proof. [Writer case](https://github.com/scidonia/zigolean/blob/23674cd/Zigolean/Writer/PushRecProof.lean) · [Entry case and split lemma](https://github.com/scidonia/zigolean/blob/23674cd/Zigolean/ParserProof/Compiled/Entries.lean)

## 3. Decisions to carry forward

- **Byte lookup is done.** Lowering and representation now share `Zigolean.Memory.readByte_map_range`. [Shared declaration](https://github.com/scidonia/zigolean/blob/23674cd/Zigolean/Memory/Interpret.lean)
- **Defer `Ptr.SeqAt` until a producer needs it.** Trial an indexed sequence predicate and split/join law when they can replace both an actual `WordsRun.reads` argument and a `TapePrefix` argument. Compare the total proof cost before promoting the interface.
- **Keep the Python wheel’s distribution checks independent.** For public distribution, the outstanding clean manylinux build and baseline-CPU run can proceed against the selected tape-fold implementation. They do not gate the Lean proof. [Wheel outcome](https://github.com/scidonia/zigolean/blob/23674cd/docs/planning/zigolean-python-json-spike-outcome.md)

**Next progress report:** name the Zig return branch now covered, the exact theorem that covers it, and which dependency of the general realization theorem it discharges. Report library savings and wheel validation separately.
