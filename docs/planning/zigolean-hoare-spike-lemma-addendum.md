# Addendum · the frame lemmas to try first

Companion to the [Hoare spike assessment](https://github.com/scidonia/zigolean/blob/main/docs/planning/zigolean-hoare-spike-assessment-a66f156.md). The source anchors below use its measurement baseline, `a66f156`.

The assessment already specifies a deduplicated control, a two-store writer, range framing within one allocation, and a held-out sentinel client. This addendum supplies the candidate interfaces and identifies the particular step in the writer where spatial reasoning should save work. The proposed declarations below still need to be kernel-checked.

## 1. Package the store footprint in the ordinary-reuse control

```lean
theorem storeBytes_frame (h : Heap) (p : PtrDesc) (i v : Nat) :
    HeapFrame h (storeBytes h p i v) (InElem p i) := by
  constructor
  · intro id off outside
    exact storeBytes_byte?_frame h p i v outside
  · intro id off outside
    exact storeBytes_initialized_frame h p i v outside
```

Expose the two existing component lemmas in a shared module. A caller then uses the existing `heapFrame_trans` to compose the record-slot and count-cell footprints. Identify element zero of the shifted record pointer with element `k` of the original pointer once. This replaces the repeated address calculation for bytes and initialization bits in the current writer. This theorem concerns the heap transformation; the operational store rule separately discharges write validity.

[Store facts](https://github.com/scidonia/zigolean/blob/a66f156/Zigolean/Writer/PushRecProof.lean#L356) · [Two-store client](https://github.com/scidonia/zigolean/blob/a66f156/Zigolean/Writer/PushRecProof.lean#L1229) · [Frame composition](https://github.com/scidonia/zigolean/blob/a66f156/Zigolean/ParserProof/Compiled/Entries.lean#L962)

## 2. Derive a width-independent disjoint-read lemma

```lean
theorem read_after_disjoint_store
    (h : Heap) (dst src : PtrDesc) (i j v : Nat)
    (apart : ElemDisjoint dst i src j) :
    Ptr.read? src (storeBytes h dst i v) j = Ptr.read? src h j
```

Start from the existing private `read?_eq_of_heapFrame`. It already handles arbitrary element widths given a frame, a live allocation before and after, equal extents, and disjointness for the bytes of the read. For a live source allocation, combine that lemma with `storeBytes_frame`, `storeBytes_lookup_some`, and the interval fact from `apart`. For an absent source allocation, use `storeBytes_lookup_none` so both reads give the same fault. Exercise both cases of disjointness: different allocations and disjoint intervals of one allocation.

Specialize the result to the writer's disjoint `u64` elements and to different `u32` entries of one buffer. Count this saving in the ordinary-reuse control. If the generalized statement fails, record the missing premise and a counterexample before narrowing it.

[Existing general read lemma](https://github.com/scidonia/zigolean/blob/a66f156/Zigolean/ParserProof/Compiled/Entries.lean#L975) · [Allocation facts](https://github.com/scidonia/zigolean/blob/a66f156/Zigolean/ParserProof/Compiled/Entries.lean#L732) · [Writer specialization](https://github.com/scidonia/zigolean/blob/a66f156/Zigolean/Writer/PushRecProof.lean#L792)

## 3. Frame the extended tape prefix across the count store

Use the existing public `PushRecPre` and `PushRecPost` throughout. The following is the proposed internal spatial proof for the two stores. It assumes the existing capacity, arithmetic, packing and disjointness premises, with `k = ws.length`.

| At this program point | Resource the writer establishes or preserves |
|---|---|
| Before writing the record | The initialized prefix represents `ws`. The next record slot and the count cell can be written. |
| After writing the record | The prefix represents `ws ++ [packedWord tag start stop]`. The count cell still holds `k`. |
| After storing `k + 1` in the count cell | Apply the count-store contract with the **entire extended prefix** framed. Recover the public count, prefix and outside-footprint postconditions. |

The decisive obligation is disjointness of the count cell from the **extended** prefix. Use the existing separation facts for the old prefix and for the newly written slot. Package the footprint of `TapePrefix` once. The existing `TapePrefix` is a whole-heap read predicate; its spatial version must entail that predicate and justify framing it over its owned range.

Compare this last client proof with the best ordinary proof using the first two lemmas and with the triples-only variant. Charge a one-off prefix rule, its footprint proof, and any machine adapter to the appropriate variant. Report whether the second store preserves the extended prefix in one frame application and how much total proof the application costs. Then run the previously agreed held-out `writeSentinels_spec` test.

[Writer precondition and postcondition](https://github.com/scidonia/zigolean/blob/a66f156/Zigolean/Writer/PushRecDefs.lean) · [Held-out sentinel theorem](https://github.com/scidonia/zigolean/blob/a66f156/Zigolean/ParserProof/Compiled/Entries.lean#L1145)
