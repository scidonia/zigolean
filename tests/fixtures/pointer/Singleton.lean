/-
Singleton regression for the nullable pointer field.

One live two-node allocation carries a fixed payload and an eight-byte `next`
field in each node. The codec recognizes the all-zero null encoding and one
placed successor encoding, and rejects every other eight-byte field. The four
cases exercise an uninitialized `next`, a fully initialized encoding the codec
rejects, an initialized null, and a placed two-node successor, at the source
assertion and at the interpreted target claim.

The layout numerals are the pinned record layout reduced: the payload occupies
bytes 0 to 4, `next` starts at byte 8, the second payload at byte 16, and the
record size is 16 bytes.
-/

import Zigolean.Memory.Assertion
import Zigolean.Memory.Interpret
import Zigolean.Representation.List
import Zigolean.Surface.Record

open Zigolean.Core
open Zigolean.Memory
open Zigolean.Semantics.Model (Heap Alloc)
open Zigolean.Lowering.Rel (Placement Placed)
open LeanLLVM (Claim bytes star Mem readByte readBytes)
open Zigolean.Representation
open Zigolean.Surface.Record

private def payload : UInt32 := 42

private def payloadBytes : List UInt8 := [42, 0, 0, 0]

private def base : Nat := 1000

private def nodeAlloc (nextInit : Bool) (nextBytes : List UInt8) : Alloc where
  extent := 32
  bytes := fun i =>
    if i < 4 then payloadBytes.getD i 0
    else if i < 8 then 0
    else if i < 16 then nextBytes.getD (i - 8) 0
    else if i < 20 then payloadBytes.getD (i - 16) 0
    else 0
  init := fun i => if i < 8 then true else if i < 16 then nextInit else true

private def heapOf (nextInit : Bool) (nextBytes : List UInt8) : Heap :=
  Zigolean.Semantics.Model.Heap.setAlloc Zigolean.Semantics.Model.Heap.empty 0
    (nodeAlloc nextInit nextBytes)

private def initMem (nextBytes : List UInt8) : Mem :=
  (List.range 32).map (fun i => (base + i, (nodeAlloc true nextBytes).bytes i))

private def absentMem (nextBytes : List UInt8) : Mem :=
  ((List.range 32).filter (fun i => (nodeAlloc false nextBytes).init i)).map
    (fun i => (base + i, (nodeAlloc false nextBytes).bytes i))

private def placement : Placement := ⟨fun _ => base, [0]⟩

private def codec : PointerCodec where
  width := nextSize
  decode := fun bs =>
    match bs with
    | [0, 0, 0, 0, 0, 0, 0, 0] => some none
    | [16, 0, 0, 0, 0, 0, 0, 0] => some (some ⟨0, size⟩)
    | _ => none

private def nullBytes : List UInt8 := [0, 0, 0, 0, 0, 0, 0, 0]

private def linkBytes : List UInt8 := [16, 0, 0, 0, 0, 0, 0, 0]

private def rejectedBytes : List UInt8 := [7, 0, 0, 0, 0, 0, 0, 0]

/-! ## Reads of the concrete memory -/

private theorem readByte_map_range (l : List Nat) (base j : Nat) (f : Nat → UInt8)
    (hnd : l.Nodup) (hjl : j ∈ l) :
    readByte (l.map (fun k => (base + k, f k))) (base + j) = some (f j) := by
  induction l with
  | nil => simp at hjl
  | cons a rest ih =>
      simp only [List.map_cons, readByte]
      rcases List.mem_cons.mp hjl with rfl | hjl'
      · simp
      · have ha : a ∉ rest := (List.nodup_cons.mp hnd).1
        have hne : base + a ≠ base + j := by
          intro hb
          have hmem : a ∈ rest := by
            rw [show j = a from (Nat.add_left_cancel hb).symm] at hjl'
            exact hjl'
          exact ha hmem
        rw [ite_eq_right hne]
        exact ih (List.nodup_cons.mp hnd).2 hjl'

private theorem readByte_initMem {nextBytes : List UInt8} {i : Nat} (hi : i < 32) :
    readByte (initMem nextBytes) (base + i) = some ((nodeAlloc true nextBytes).bytes i) :=
  readByte_map_range (List.range 32) base i (fun k => (nodeAlloc true nextBytes).bytes k)
    List.nodup_range (List.mem_range.mpr hi)

private theorem heapOf_lookup_zero (nextInit : Bool) (nextBytes : List UInt8) :
    (heapOf nextInit nextBytes).lookup 0 = some (nodeAlloc nextInit nextBytes) := by
  simp [heapOf, Zigolean.Semantics.Model.Heap.lookup,
    Zigolean.Semantics.Model.Heap.setAlloc]

/-! ## The two-node allocation is placed into the concrete memory -/

private theorem placedNull :
    Placed (heapOf true nullBytes) placement (initMem nullBytes) := by
  refine ⟨?_, ?_, ?_⟩
  · intro id
    constructor
    · intro hid
      have hid0 : id = 0 := by simpa [placement] using hid
      subst hid0
      exact ⟨nodeAlloc true nullBytes, heapOf_lookup_zero true nullBytes⟩
    · rintro ⟨a, ha⟩
      by_cases h0 : id = 0
      · subst h0
        simp [placement]
      · have hnone : (heapOf true nullBytes).lookup id = none := by
          simp [heapOf, Zigolean.Semantics.Model.Heap.lookup,
            Zigolean.Semantics.Model.Heap.setAlloc,
            Zigolean.Semantics.Model.Heap.empty, h0]
        rw [hnone] at ha
        cases ha
  · intro id id' a a' hid hid' hne _ _ i _ j _
    have h0 : id = 0 := by simpa [placement] using hid
    have h0' : id' = 0 := by simpa [placement] using hid'
    exact absurd (h0.trans h0'.symm) hne
  · intro id a hlive ha i hi
    have hid0 : id = 0 := by simpa [placement] using hlive
    subst hid0
    have ha' : a = nodeAlloc true nullBytes := by
      have h := ha
      rw [heapOf_lookup_zero] at h
      exact (Option.some.inj h).symm
    subst ha'
    show readByte (initMem nullBytes) (base + i) =
      if (nodeAlloc true nullBytes).init i then some ((nodeAlloc true nullBytes).bytes i) else none
    rw [readByte_initMem (by simpa [nodeAlloc] using hi)]
    by_cases h8 : i < 8 <;> by_cases h16 : i < 16 <;> simp [nodeAlloc, h8, h16]

private theorem placedLink :
    Placed (heapOf true linkBytes) placement (initMem linkBytes) := by
  refine ⟨?_, ?_, ?_⟩
  · intro id
    constructor
    · intro hid
      have hid0 : id = 0 := by simpa [placement] using hid
      subst hid0
      exact ⟨nodeAlloc true linkBytes, heapOf_lookup_zero true linkBytes⟩
    · rintro ⟨a, ha⟩
      by_cases h0 : id = 0
      · subst h0
        simp [placement]
      · have hnone : (heapOf true linkBytes).lookup id = none := by
          simp [heapOf, Zigolean.Semantics.Model.Heap.lookup,
            Zigolean.Semantics.Model.Heap.setAlloc,
            Zigolean.Semantics.Model.Heap.empty, h0]
        rw [hnone] at ha
        cases ha
  · intro id id' a a' hid hid' hne _ _ i _ j _
    have h0 : id = 0 := by simpa [placement] using hid
    have h0' : id' = 0 := by simpa [placement] using hid'
    exact absurd (h0.trans h0'.symm) hne
  · intro id a hlive ha i hi
    have hid0 : id = 0 := by simpa [placement] using hlive
    subst hid0
    have ha' : a = nodeAlloc true linkBytes := by
      have h := ha
      rw [heapOf_lookup_zero] at h
      exact (Option.some.inj h).symm
    subst ha'
    show readByte (initMem linkBytes) (base + i) =
      if (nodeAlloc true linkBytes).init i then some ((nodeAlloc true linkBytes).bytes i) else none
    rw [readByte_initMem (by simpa [nodeAlloc] using hi)]
    by_cases h8 : i < 8 <;> by_cases h16 : i < 16 <;> simp [nodeAlloc, h8, h16]

/-! ## Field reads at the two node offsets -/

private theorem sourcePayloadZero {nextBytes : List UInt8} {k : Nat}
    (hk : k < (u32Bytes payload).length) :
    sourceByte? (heapOf true nextBytes) ⟨0, 0 + payloadOffset + k⟩ =
      some ((u32Bytes payload)[k]'hk) := by
  have hbytes : u32Bytes payload = payloadBytes := by decide
  simp only [hbytes] at hk ⊢
  have hk4 : k < 4 := hk
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;>
    simp [sourceByte?, heapOf_lookup_zero, nodeAlloc, payloadOffset, payloadBytes]

private theorem sourcePayloadSize {nextBytes : List UInt8} {k : Nat}
    (hk : k < (u32Bytes payload).length) :
    sourceByte? (heapOf true nextBytes) ⟨0, size + payloadOffset + k⟩ =
      some ((u32Bytes payload)[k]'hk) := by
  have hbytes : u32Bytes payload = payloadBytes := by decide
  simp only [hbytes] at hk ⊢
  have hk4 : k < 4 := hk
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;>
    simp [sourceByte?, heapOf_lookup_zero, nodeAlloc, payloadOffset, payloadBytes, size]

private theorem zigNullField :
    ZigHolds codec (heapOf true nullBytes)
      (Assertion.pointerField 0 nextOffset nextSize none) := by
  show (sourceReadBytes (heapOf true nullBytes) 0 nextOffset codec.width).bind codec.decode =
    some none
  decide

private theorem zigLinkField :
    ZigHolds codec (heapOf true linkBytes)
      (Assertion.pointerField 0 nextOffset nextSize (some ⟨0, size⟩)) := by
  show (sourceReadBytes (heapOf true linkBytes) 0 nextOffset codec.width).bind codec.decode =
    some (some ⟨0, size⟩)
  decide

private theorem zigSizeField :
    ZigHolds codec (heapOf true linkBytes)
      (Assertion.pointerField 0 (size + nextOffset) nextSize none) := by
  show (sourceReadBytes (heapOf true linkBytes) 0 (size + nextOffset) codec.width).bind
    codec.decode = some none
  decide

private theorem zigNullZero :
    ZigHolds codec (heapOf true nullBytes) (NodeFields ⟨0, 0⟩ payload none) := by
  refine ⟨?_, ?_, nodeFields_disjoint _ _ _⟩
  · intro k hk
    exact sourcePayloadZero hk
  · exact zigNullField

private theorem zigLinkZero :
    ZigHolds codec (heapOf true linkBytes) (NodeFields ⟨0, 0⟩ payload (some ⟨0, size⟩)) := by
  refine ⟨?_, ?_, nodeFields_disjoint _ _ _⟩
  · intro k hk
    exact sourcePayloadZero hk
  · exact zigLinkField

private theorem zigLinkSize :
    ZigHolds codec (heapOf true linkBytes) (NodeFields ⟨0, size⟩ payload none) := by
  refine ⟨?_, ?_, nodeFields_disjoint _ _ _⟩
  · intro k hk
    exact sourcePayloadSize hk
  · exact zigSizeField

private theorem claimNullZero :
    (nodeClaim codec placement ⟨0, 0⟩ payload none).holds (initMem nullBytes) := by
  refine ⟨nodeClaim_fields_disjoint rfl, ?_, ?_⟩
  · show readBytes (initMem nullBytes) (placement.base 0 + 0 + 0) (u32Bytes payload).length =
      some (u32Bytes payload)
    rw [u32Bytes_length]
    decide
  · show (readBytes (initMem nullBytes) (placement.base 0 + 0 + 8) codec.width).bind
      codec.decode = some none
    decide

private theorem claimLinkZero :
    (nodeClaim codec placement ⟨0, 0⟩ payload (some ⟨0, size⟩)).holds (initMem linkBytes) := by
  refine ⟨nodeClaim_fields_disjoint rfl, ?_, ?_⟩
  · show readBytes (initMem linkBytes) (placement.base 0 + 0 + 0) (u32Bytes payload).length =
      some (u32Bytes payload)
    rw [u32Bytes_length]
    decide
  · show (readBytes (initMem linkBytes) (placement.base 0 + 0 + 8) codec.width).bind
      codec.decode = some (some ⟨0, size⟩)
    decide

/-! ## Case (a): an uninitialized `next` is rejected at both ends -/

example : ¬ ZigHolds codec (heapOf false nullBytes) (NodeFields ⟨0, 0⟩ payload none) := by
  intro h
  obtain ⟨-, hptr, -⟩ := h
  have hp : (sourceReadBytes (heapOf false nullBytes) 0 (0 + nextOffset) codec.width).bind
      codec.decode = some none := by
    simpa [Assertion.pointerField, sourceMemOf] using hptr
  exact absurd hp (by decide)

example : ¬ (nodeClaim codec placement ⟨0, 0⟩ payload none).holds (absentMem nullBytes) := by
  intro h
  obtain ⟨-, -, hptr⟩ := h
  have hp : (readBytes (absentMem nullBytes) (placement.base 0 + 0 + nextOffset) codec.width).bind
      codec.decode = some none := by
    simpa [pointerClaim] using hptr
  exact absurd hp (by decide)

example : ¬ (interpret codec placement (NodeFields ⟨0, 0⟩ payload none)).holds
    (absentMem nullBytes) := by
  intro h
  obtain ⟨-, hptr, -⟩ := h
  have hp : (readBytes (absentMem nullBytes) (placement.base 0 + (0 + nextOffset))
      codec.width).bind codec.decode = some none := by
    simpa [Assertion.pointerField, sourceMemOfMem] using hptr
  exact absurd hp (by decide)

/-! ## Case (b): a fully initialized encoding the codec rejects is rejected -/

example : ¬ ZigHolds codec (heapOf true rejectedBytes) (NodeFields ⟨0, 0⟩ payload none) := by
  intro h
  obtain ⟨-, hptr, -⟩ := h
  have hp : (sourceReadBytes (heapOf true rejectedBytes) 0 (0 + nextOffset) codec.width).bind
      codec.decode = some none := by
    simpa [Assertion.pointerField, sourceMemOf] using hptr
  exact absurd hp (by decide)

example : ¬ ZigHolds codec (heapOf true rejectedBytes)
    (NodeFields ⟨0, 0⟩ payload (some ⟨0, size⟩)) := by
  intro h
  obtain ⟨-, hptr, -⟩ := h
  have hp : (sourceReadBytes (heapOf true rejectedBytes) 0 (0 + nextOffset) codec.width).bind
      codec.decode = some (some ⟨0, size⟩) := by
    simpa [Assertion.pointerField, sourceMemOf] using hptr
  exact absurd hp (by decide)

example : ¬ (nodeClaim codec placement ⟨0, 0⟩ payload none).holds (initMem rejectedBytes) := by
  intro h
  obtain ⟨-, -, hptr⟩ := h
  have hp : (readBytes (initMem rejectedBytes) (placement.base 0 + 0 + nextOffset) codec.width).bind
      codec.decode = some none := by
    simpa [pointerClaim] using hptr
  exact absurd hp (by decide)

example : ¬ (interpret codec placement (NodeFields ⟨0, 0⟩ payload none)).holds
    (initMem rejectedBytes) := by
  intro h
  obtain ⟨-, hptr, -⟩ := h
  have hp : (readBytes (initMem rejectedBytes) (placement.base 0 + (0 + nextOffset))
      codec.width).bind codec.decode = some none := by
    simpa [Assertion.pointerField, sourceMemOfMem] using hptr
  exact absurd hp (by decide)

/-! ## Case (c): an initialized null is accepted at both ends -/

example : ZigHolds codec (heapOf true nullBytes) (NodeFields ⟨0, 0⟩ payload none) :=
  zigNullZero

example : (nodeClaim codec placement ⟨0, 0⟩ payload none).holds (initMem nullBytes) :=
  claimNullZero

example : (interpret codec placement (NodeFields ⟨0, 0⟩ payload none)).holds
    (initMem nullBytes) :=
  ((nodeFields_interpret_agrees codec placement ⟨0, 0⟩ payload none rfl).1
    (initMem nullBytes)).mpr claimNullZero

example : (interpret codec placement (Assertion.pointerField 0 nextOffset nextSize none)).holds
    (initMem nullBytes) :=
  interpret_holds_pointerField placedNull rfl
    ⟨nodeAlloc true nullBytes, heapOf_lookup_zero true nullBytes, by decide⟩ zigNullField

/-! ## Case (d): a placed two-node successor is accepted -/

example : ZigHolds codec (heapOf true linkBytes) (NodeFields ⟨0, 0⟩ payload (some ⟨0, size⟩)) :=
  zigLinkZero

example : (nodeClaim codec placement ⟨0, 0⟩ payload (some ⟨0, size⟩)).holds
    (initMem linkBytes) :=
  claimLinkZero

example : (interpret codec placement (NodeFields ⟨0, 0⟩ payload (some ⟨0, size⟩))).holds
    (initMem linkBytes) := by
  refine interpret_holds_star
    (P := Assertion.scalarField 0 payloadOffset (u32Bytes payload))
    (Q := Assertion.pointerField 0 nextOffset nextSize (some ⟨0, size⟩))
    (Bp := Footprint.range 0 payloadOffset (u32Bytes payload).length)
    (Wp := Footprint.empty) (Bq := Footprint.empty) (Wq := Footprint.range 0 nextOffset 1)
    placedLink zigLinkZero (depends_scalarField 0 payloadOffset (u32Bytes payload))
    (depends_pointerField 0 nextOffset nextSize (some ⟨0, size⟩)) ?_ ?_
  · refine ⟨?_, ?_⟩
    · intro l hl
      obtain ⟨halloc, -, hlt⟩ := Footprint.mem_range_iff.mp hl
      refine ⟨nodeAlloc true linkBytes, ?_, ?_⟩
      · rw [halloc]
        exact heapOf_lookup_zero true linkBytes
      · show l.off < 32
        have hlt' : l.off < (u32Bytes payload).length := by
          simpa [payloadOffset] using hlt
        have hlen : (u32Bytes payload).length = 4 := by
          rw [u32Bytes_length]
          rfl
        rw [hlen] at hlt'
        exact Nat.lt_of_lt_of_le hlt' (by decide)
    · intro l hl
      exact absurd hl (Footprint.mem_empty l)
  · refine ⟨?_, ?_⟩
    · intro l hl
      exact absurd hl (Footprint.mem_empty l)
    · intro l hl
      obtain ⟨halloc, hle, hlt⟩ := Footprint.mem_range_iff.mp hl
      have hoff : l.off = nextOffset :=
        Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) hle
      refine ⟨nodeAlloc true linkBytes, ?_, ?_⟩
      · rw [halloc]
        exact heapOf_lookup_zero true linkBytes
      · show l.off + codec.width ≤ (nodeAlloc true linkBytes).extent
        rw [hoff]
        decide

example : ZigHolds codec (heapOf true linkBytes) (NodeFields ⟨0, size⟩ payload none) :=
  zigLinkSize

example : (ListRep (some ⟨0, 0⟩) [payload, payload] [⟨0, 0⟩, ⟨0, size⟩]).holds
    (sourceMemOf codec (heapOf true linkBytes)) := by
  refine ListRep_two_fold (q := some ⟨0, size⟩) rfl ⟨zigLinkZero, ?_, ?_⟩
  · exact ListRep_singleton_fold rfl zigLinkSize
  · rw [nodeFields_fp, ListRep_fp]
    decide

#print axioms payload
#print axioms payloadBytes
#print axioms base
#print axioms nodeAlloc
#print axioms heapOf
#print axioms initMem
#print axioms absentMem
#print axioms placement
#print axioms codec
#print axioms nullBytes
#print axioms linkBytes
#print axioms rejectedBytes
#print axioms readByte_map_range
#print axioms readByte_initMem
#print axioms heapOf_lookup_zero
#print axioms placedNull
#print axioms placedLink
#print axioms sourcePayloadZero
#print axioms sourcePayloadSize
#print axioms zigNullField
#print axioms zigLinkField
#print axioms zigSizeField
#print axioms zigNullZero
#print axioms zigLinkZero
#print axioms zigLinkSize
#print axioms claimNullZero
#print axioms claimLinkZero
