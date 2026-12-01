# Zigolean handoff — Representation predicates and verified pointer lowering

**1 December 2026 · Collector [5684686](https://github.com/scidonia/zigolean/tree/56846867e87e547a9c850d387ae12509cc65e71f)**

Finish the LLVM refinement of `packNonzero`. Then use an in-place linked-list reversal to demonstrate the larger workflow. Write the implementation in Zig, specify its effect over an inductive Lean list, verify the pointer operations using memory predicates, and transport the resulting contract to the exact emitted LLVM. An independently proved consumer must be able to use that contract.

## 1. Reuse Lean-LLVM as the target interpretation

Keep Lean-LLVM pinned at `dcfcb07` for the first implementation. Use its memory predicates and lemmas directly in target proofs. On the Zig side, state assertions over logical allocation identities and offsets. **Use placement to interpret a Zig memory assertion as an LLVM memory assertion.** The relevant interface is the placement relation and its preservation by execution.

| Existing Lean-LLVM interface | Use in Zigolean |
| --- | --- |
| `BytesAt`, `bytes` and `extent` | State the initialized byte encoding of a scalar or pointer field and its target footprint. |
| `HeapLogic`'s footprint-bearing `Claim` and lowercase `star` | Compose claims about separate fields, nodes and retained caller storage. The assertions hold on the same target memory and their footprints must be disjoint. |
| `DependsOn`, `UnchangedOn` and frame lemmas | Transport facts about a retained footprint across stores. Prove locality for every new compound claim. `Claim` itself has fields for a proposition and a footprint, so locality is an additional property to prove. |
| `Rights` and `Owns` | Reuse the applicable final-state guarantees about presence and confinement of changes. Keep entry authority and permission for each executed access in the source contract and simulation. |
| Pointer `loadValue` and `storeValue`, plus byte encoding lemmas | Connect typed pointer fields to modeled LLVM pointer operations for the pinned target and layout. |
| `MemContract` and `Satisfies` | Package the actual return and memory guarantee of the emitted body, with a sufficient fuel bound. |

Lean-LLVM also has a memory-splitting uppercase `Star` in `Permissions.lean`. Start with lowercase `star` over footprints. It fits the current placement proof and lets us frame by address agreement using the memory we already have. Introduce a richer resource algebra when a concrete use case requires shared borrows, allocation lifetimes, or fractional permissions.

At the source, a footprint is a set of logical byte locations `(AllocId, offset)`. Define its target image using `placement.base id + offset`. Prove, for live in-bounds footprints and a valid placement, that separation is preserved. Distinct allocations map to disjoint extents, and distinct offsets of one allocation map to distinct addresses. Intentional overlap maps to overlap and uses one coherent account of the shared bytes. An aliased read-only view and a writer can observe the same bytes under the same authorization arrangement.

Use this initial theorem shape for the supported assertion constructors. Names are schematic.

```text
Placed(heap, placement, mem) ∧ ZigHolds(P, heap)
  ⇒ (interpret placement P).holds mem

SeparatedValidFootprints(placement, P, Q)
  ⇒ interpret placement (P ⋆ Q)
       agrees with LeanLLVM.star (interpret placement P) (interpret placement Q)
```

Here “agrees” means the same interpreted footprint and equivalent holding propositions on the stated domain. Prove the rule for byte ranges, scalar and pointer fields, separating conjunction, and pure facts. Carry existential witnesses such as the ordered node identities explicitly through the first representation theorem. Each witness determines its footprint. Introduce the existential around the interpreted claim after supplying that footprint. This avoids assigning a single footprint to a predicate whose nodes vary with its witness.

The target interpretation preserves modeled storage facts. A source authority to mutate an allocation belongs to the source contract. To transport access confinement, the lowering proof must show the address, width and mode of each access are permitted. Final byte equality cannot detect a read outside the footprint or a write that is later undone. Use `Rights` where its post-state presence requirement holds. Track writable capacity and initialized bytes separately where a buffer is only partly filled.

**Initialization boundary.** Current `Placement.Bytes` maps a logically uninitialized byte to absence from the LLVM model’s byte map. A real destination may have stale physical bytes there. Use the existing relation for the model proof. Carry logical initialization as part of the native correspondence and require agreement on initialized bytes. Prove that reads use initialized storage and that writes can initialize fresh logical bytes. Record padding can remain outside the initialized fields.

[Lean-LLVM claims](https://github.com/scidonia/lean-llvm/blob/dcfcb07/LeanLLVM/HeapLogic.lean#L325) · [Rights](https://github.com/scidonia/lean-llvm/blob/dcfcb07/LeanLLVM/Permissions.lean#L142) · [Frame rules](https://github.com/scidonia/lean-llvm/blob/dcfcb07/LeanLLVM/FramePredicate.lean#L306) · [Zigolean placement](https://github.com/scidonia/zigolean/blob/5684686/Zigolean/Lowering/Rel/Placement.lean)

## 2. Finish the byte-slice vertical slice

The source theorem `packNonzero_correct` and the emitter are available. At the pinned collector head, `store_segment`, `load_segment` and `join_segment` prove behavior for explicitly constructed LLVM fragments. Adapt these results to the instructions emitted at the actual program points.

1. Relate each live source local to the emitter's current operand or operand pair. Include the incoming edge at a join. Use the exact operand map generated for loop-header `phi` nodes.
2. Prove the preheader establishes the related loop-head state, each source iteration matches a finite target path to the next head, and the false guard leads to the correct return. Reuse the source variant `srcLen - i` to derive a target budget from the entry ABI. Verify offset width, address arithmetic and initialized reads for the admitted ranges. The modeled index premises should be explicit in the lifted precondition.
3. Prove `Satisfies noCalls emittedPack liftedPackContract` under the existing source and placement premises. The contract returns `k`, establishes the exact compacted output and initialization in `dst[0..k)`, and preserves the source and retained memory. Connect the proved core to the real Zig fixture admitted by the front end. State the front-end check or theorem used for that connection.
4. Compose the producer with the hand-authored LLVM `sumBytes` consumer. Its entry must follow from the producer's actual exit state, through the same address and returned length. A reader requiring `k+1` bytes must remain unprovable from the producer's guarantee alone.

[Source proof](https://github.com/scidonia/zigolean/blob/5684686/Zigolean/Theory/Source/PackNonzero.lean#L478) · [Primitive simulation](https://github.com/scidonia/zigolean/blob/5684686/Zigolean/Lowering/Rel/Sim.lean#L339) · [Loop emitter](https://github.com/scidonia/zigolean/blob/5684686/Zigolean/Lowering/Emit/Stmt.lean#L183)

## 3. Prove and lower a pointer-based representation

Admit a single fixed-layout record with a `u32` payload and a nullable pointer to the next node. Start with live caller-provided nodes. Pin field offsets, size, alignment and pointer encoding with evidence for the selected ABI. Model a logical pointer using allocation identity and offset, with a separate null case. Field operations check their typed location and required permissions. Map typed pointers to LLVM pointers through placement, reserving the target null encoding and ensuring field spans fit without wrap. The pinned LLVM model executes pointer loads and stores using byte encodings. Document the provenance and native ABI assumptions of that correspondence.

Use a predicate of this shape in Lean. Keep the node sequence as a ghost witness that identifies the footprint and makes node reuse observable in the proof.

```text
ListRep(null, [], []) = emp
ListRep(p, x :: xs, n :: ns) =
  exists q,
    NodeFields(p, n, value = x, next = q) ⋆ ListRep(q, xs, ns)
```

The other cases are impossible. Prove unfold and fold rules. `NodeFields` records initialized fields and their values, with liveness and layout supplied by the heap and the declared node format. The reversal contract supplies authority to rewrite the `next` fields. The separating conjunction excludes repeated nodes in the simple list representation, and the witness records the order of the nodes independently of duplicate payload values. On the LLVM side, interpret the two fields as byte claims at their placed offsets. Prove the interpreted claims describe the same abstract list.

**Reversal contract.** Given `ListRep(head, xs, ns)`, return a new head satisfying `ListRep(result, xs.reverse, ns.reverse)`. Preserve caller memory outside the `next` fields, keep allocation identities and payloads, and justify every pointer access. Use `todo.length` for termination. During the loop, prove the reversed prefix and remaining suffix are disjoint, with `done.reverse ++ todo = xs` and the corresponding equation for node identities. Read and save the old next pointer before writing the new link. Re-establish the two list predicates by transferring the head node of the remaining list to the reversed prefix.

**Consumer test.** Verify a list traversal against the read view of the same predicate. It should consume the reversal contract without reopening the reversal proof. A sum is a useful read-only client and is order insensitive. Retain the exact reversed-list postcondition and add an order-sensitive client or regression, such as a fold with a defined modular recurrence. Include empty, singleton, repeated-payload and noncontiguous-node cases. The exclusive list precondition must rule out a repeated node or cycle.

## 4. Merge evidence

| Checkpoint | Evidence |
| --- | --- |
| **Byte loop** | The source contract lifts to the exact result of lowering `packNonzero`, with defined completion, prefix contents and initialization, and frame preservation. |
| **Predicate interpretation** | Initialized source field facts map to LLVM byte claims. Disjoint logical footprints map to disjoint extents. A framed pointer-field update preserves an unrelated node and works through the same interpretation. |
| **Pointer algorithm** | In-place reversal and its consumer compose by their published contracts. The emitted LLVM establishes the ordered abstract result, node reuse, access confinement and termination under the stated preconditions. |
| **Native artifact** | LLVM verification and build consume the emitted IR tied to the theorem. Check the linked ABI, record artifact hashes and backend assumptions, and compare the native result with a reference on the same inputs. |

Keep Zig representations, their interpretation and source-specific placement in Zigolean. Put reusable byte-encoding, LLVM operation and target frame lemmas upstream in Lean-LLVM. Keep proof obligations on the exact emitted body and record the Lean axiom footprint under the repository's existing rules. The inspected baseline here is a source review. No fresh pinned build was run for this handoff.
