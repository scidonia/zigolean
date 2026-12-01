# Zigolean handoff — Make the nullable-pointer contract safe to load

**1 December 2026 · Collector [`b5a55c8`](https://github.com/scidonia/zigolean/tree/b5a55c89eabac02bac478b6e1c4bb18401e4ffc9) · Main [`15c3a95`](https://github.com/scidonia/zigolean/tree/15c3a95)**

**First assignment. Distinguish an initialized null pointer from a failed read or decode. Then prove that one actual emitted LLVM `next` load returns the successor described by `NodeFields`.** Start the reversal proof once this load rule is available. The `packNonzero` loop proof can advance independently.

## What landed

The collector has the nullable node front end, logical memory assertions, and placement-based interpretation into Lean-LLVM claims. `ListRep head xs ns` relates a pointer chain to a Lean list of payloads and an ordered witness of node identities. `interpret_listRep_agrees` connects it to a recursive target claim, including the footprint. This supplies the vocabulary for contracts. The branch still needs the executable pointer operations and proofs about their emitted LLVM.

[Node elaborator](https://github.com/scidonia/zigolean/blob/b5a55c8/Zigolean/Elab/Node.lean) · [List interpretation theorem](https://github.com/scidonia/zigolean/blob/b5a55c8/Zigolean/Representation/List.lean#L447) · [Roadmap](https://github.com/scidonia/zigolean/blob/b5a55c8/ROADMAP-POINTER.md)

## 1. Repair the pointer assertion at its source

At this revision `PointerCodec.decode : List UInt8 → Option Loc` uses `none` for null and failed decoding. The memory view also uses `none` when the field bytes cannot be read. Since `pointerField … none` and the target `pointerClaim … none` assert equality with this result, a live, in-bounds singleton with an initialized payload and absent `next` bytes can satisfy the null-tail assertion. The field-window premise establishes extent. Initialization and successful decoding need their own evidence.

Use `Option (Option Loc)` or an equivalent explicit result type. With nested options the contract is:

| Result | Meaning |
| --- | --- |
| `none` | Read or decode failed |
| `some none` | All field bytes were read and successfully decoded as null |
| `some (some loc)` | All field bytes were read and successfully decoded as a pointer to `loc` |

Keep the expected semantic successor as `Option Loc`. Require the actual field read to return `some expected`. Apply this rule to both source and target views and to their field claims. Re-establish the interpretation, footprint locality, framing, and `ListRep` fold and unfold results. Keep padding outside the field assertions. The codec used by the execution theorem must relate admitted non-null pointers to their placed addresses and recognize the target's designated null encoding.

Add a regression at the singleton level with a live allocation and in-bounds fields. Hold the payload fixed. Reject an uninitialized `next` and a fully initialized encoding that the chosen codec rejects. Accept an initialized null and retain a positive two-node case for a non-null successor. Exercise the source and interpreted target assertions. This catches accidental weakening at either end of placement.

[Codec and memory views](https://github.com/scidonia/zigolean/blob/b5a55c8/Zigolean/Memory/Interpret.lean#L21) · [Target pointer claim](https://github.com/scidonia/zigolean/blob/b5a55c8/Zigolean/Memory/Interpret.lean#L94) · [Source field assertion](https://github.com/scidonia/zigolean/blob/b5a55c8/Zigolean/Memory/Assertion.lean#L35)

## 2. Prove an emitted `next` load

Use a typed fixture that loads a node's `next` field. Tie the theorem to the exact emitted body or counted segment. Under placement, a valid node layout, the revised `NodeFields` assertion and the necessary read access, prove that execution:

- Reaches the actual exit within the stated bound and without modeled undefined behavior.
- Reads only the admitted pointer field at the placed offset and width, and preserves memory.
- Returns the target null value for an initialized null field, or the placed address of the represented successor for a valid non-null field.

Handle the two valid cases through the same theorem and retain the failing cases as regressions. Use the existing Lean-LLVM byte and frame machinery. Keep any generic LLVM pointer-load facts upstream and the representation and placement facts in Zigolean.

## 3. Continue the two proof threads

| Work | Evidence to land |
| --- | --- |
| **Byte loop** | Prove `Satisfies` for the actual emitted `packNonzero` using its generated operand map, loop invariant, and a sufficient target budget. Establish the exact initialized output prefix and the retained frame. The hand-authored consumer should derive its entry condition from that exit. |
| **Pointer algorithm** | Prove the corresponding emitted `next` store with a frame. Use both field rules for reversal. Show that reversal returns the same node identities in reverse order, keeps payloads, and changes only link fields. An independent traversal should consume the published list contract. |
| **Artifact** | Tie the checked LLVM body to the emitted IR and linked build. Record ABI and backend assumptions separately from the Lean theorem. |

Record the pinned build and axiom checks when landing proof changes. This handoff is based on inspection of the named branch heads and theorem statements. The pinned build and the proposed regressions were not rerun here.
