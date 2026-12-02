/-
The noncontiguous-node list fixture.

Two live allocations at bases `1000` and `2000` each carry one node, the first
linking to the second and the second linking to null. The payloads differ (`7`
then `9`), so the post's payload order is `[9, 7]` and the order-sensitive fold
differs from the original order's fold. The final inequality is the
order-sensitive regression at the contract's post state.
-/

import Zigolean.Representation.Consumer
import Zigolean.Lowering.Reverse.Basic
import Zigolean.Surface.Record

open Zigolean.Core
open Zigolean.Memory
open Zigolean.Semantics.Model (Heap Alloc)
open Zigolean.Lowering.Rel (Placement Placed)
open Zigolean.Lowering.Load (targetAddress)
open LeanLLVM (Mem Value Outcome readByte readBytes bytesToNat natToBytes runFuel noCalls)
open LeanLLVM.Refinement
open Zigolean.Representation
open Zigolean.Representation.Consumer
open Zigolean.Lowering.Reverse
open Zigolean.Surface.Record

private def payload0 : UInt32 := 7

private def payload1 : UInt32 := 9

private def base0 : Nat := 1000

private def base1 : Nat := 2000

private def extent : Nat := 16

private def node0 : Loc := ⟨0, 0⟩

private def node1 : Loc := ⟨1, 0⟩

private def nodes : List Loc := [node0, node1]

private def alloc0 : Alloc where
  extent := extent
  bytes := fun i =>
    if i < 4 then [7, 0, 0, 0].getD i 0
    else if i < 8 then 0
    else if i < 16 then (natToBytes base1 nextSize).getD (i - 8) 0
    else 0
  init := fun _ => true

private def alloc1 : Alloc where
  extent := extent
  bytes := fun i =>
    if i < 4 then [9, 0, 0, 0].getD i 0
    else 0
  init := fun _ => true

private def heap : Heap :=
  Zigolean.Semantics.Model.Heap.setAlloc
    (Zigolean.Semantics.Model.Heap.setAlloc
      Zigolean.Semantics.Model.Heap.empty 0 alloc0) 1 alloc1

private def mem : Mem :=
  (List.range extent).map (fun i => (base0 + i, alloc0.bytes i)) ++
    (List.range extent).map (fun i => (base1 + i, alloc1.bytes i))

private def placement : Placement :=
  ⟨fun id => if id = 0 then base0 else if id = 1 then base1 else 0, [0, 1]⟩

private def codec : PointerCodec where
  width := nextSize
  decode := fun bs =>
    if bytesToNat bs = targetAddress placement none then some none
    else if bytesToNat bs = targetAddress placement (some node0) then some (some node0)
    else if bytesToNat bs = targetAddress placement (some node1) then some (some node1)
    else none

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

private theorem readByte_map_range_none (l : List Nat) (base j : Nat) (f : Nat → UInt8)
    (h : j ∉ l) :
    readByte (l.map (fun k => (base + k, f k))) (base + j) = none := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.map_cons, readByte]
      have ha : base + a ≠ base + j := by
        intro hb
        have hja : j = a := (Nat.add_left_cancel hb).symm
        exact h (hja ▸ List.mem_cons_self)
      rw [if_neg ha]
      exact ih (fun hmem => h (List.mem_cons_of_mem a hmem))

private theorem readByte_append_left {l1 l2 : List (Nat × UInt8)} {addr : Nat}
    (h : readByte l1 addr ≠ none) :
    readByte (l1 ++ l2) addr = readByte l1 addr := by
  induction l1 with
  | nil => exact (h rfl).elim
  | cons p rest ih =>
      obtain ⟨a, b⟩ := p
      by_cases ha : a = addr
      · simp [List.cons_append, readByte, ha]
      · have h' : readByte rest addr ≠ none := by
          intro hr
          exact h (by simp [readByte, ha, hr])
        simp [List.cons_append, readByte, ha, ih h']

private theorem readByte_append_right {l1 l2 : List (Nat × UInt8)} {addr : Nat}
    (h : readByte l1 addr = none) :
    readByte (l1 ++ l2) addr = readByte l2 addr := by
  induction l1 with
  | nil => rfl
  | cons p rest ih =>
      obtain ⟨a, b⟩ := p
      by_cases ha : a = addr
      · simp [readByte, ha] at h
      · have h' : readByte rest addr = none := by
          simpa [readByte, ha] using h
        simp [List.cons_append, readByte, ha, ih h']

private theorem readByte_mem_left {i : Nat} (hi : i < extent) :
    readByte mem (base0 + i) = some (alloc0.bytes i) := by
  have hleft : readByte ((List.range extent).map
      (fun k => (base0 + k, alloc0.bytes k))) (base0 + i) = some (alloc0.bytes i) :=
    readByte_map_range (List.range extent) base0 i alloc0.bytes List.nodup_range
      (List.mem_range.mpr hi)
  have hne : readByte ((List.range extent).map
      (fun k => (base0 + k, alloc0.bytes k))) (base0 + i) ≠ none := by
    rw [hleft]
    simp
  show readByte (((List.range extent).map (fun k => (base0 + k, alloc0.bytes k))) ++
      ((List.range extent).map (fun k => (base1 + k, alloc1.bytes k)))) (base0 + i) = _
  rw [readByte_append_left hne]
  exact hleft

private theorem readByte_mem_right {i : Nat} (hi : i < extent) :
    readByte mem (base1 + i) = some (alloc1.bytes i) := by
  have hnone : readByte ((List.range extent).map
      (fun k => (base0 + k, alloc0.bytes k))) (base1 + i) = none := by
    have hnot : (1000 + i) ∉ List.range extent := by
      rw [List.mem_range]
      show ¬ (1000 + i < 16)
      omega
    have h := readByte_map_range_none (List.range extent) base0 (1000 + i)
      alloc0.bytes hnot
    have harg : base0 + (1000 + i) = base1 + i := by
      show 1000 + (1000 + i) = 2000 + i
      omega
    simpa [harg] using h
  have hright : readByte ((List.range extent).map
      (fun k => (base1 + k, alloc1.bytes k))) (base1 + i) = some (alloc1.bytes i) :=
    readByte_map_range (List.range extent) base1 i alloc1.bytes List.nodup_range
      (List.mem_range.mpr hi)
  show readByte (((List.range extent).map (fun k => (base0 + k, alloc0.bytes k))) ++
      ((List.range extent).map (fun k => (base1 + k, alloc1.bytes k)))) (base1 + i) = _
  rw [readByte_append_right hnone]
  exact hright

private theorem u8_get_eq_getD {l : List UInt8} {k : Nat} (hk : k < l.length) :
    l[k]'hk = l.getD k 0 := by
  induction l generalizing k with
  | nil => exact absurd hk (by simp)
  | cons a rest ih =>
      cases k with
      | zero => rfl
      | succ k => exact ih (by simpa using hk)

theorem noncontiguous_placed : Placed heap placement mem := by
  refine ⟨?_, ?_, ?_⟩
  · intro id
    constructor
    · intro hid
      have hcases : id = 0 ∨ id = 1 := by simpa [placement] using hid
      rcases hcases with rfl | rfl
      · exact ⟨alloc0, by simp [heap, Heap.lookup, Heap.setAlloc]⟩
      · exact ⟨alloc1, by simp [heap, Heap.lookup, Heap.setAlloc]⟩
    · rintro ⟨a, ha⟩
      have hcases : id = 0 ∨ id = 1 := by
        by_cases h0 : id = 0
        · exact Or.inl h0
        · right
          by_cases h1 : id = 1
          · exact h1
          · exfalso
            have hnone : heap.lookup id = none := by
              simp [heap, Heap.lookup, Heap.setAlloc, Heap.empty, h0, h1]
            rw [hnone] at ha
            cases ha
      rcases hcases with rfl | rfl <;> simp [placement]
  · intro id id' a a' hid hid' hne ha ha' i hi j hj heq
    have hcases : id = 0 ∨ id = 1 := by simpa [placement] using hid
    have hcases' : id' = 0 ∨ id' = 1 := by simpa [placement] using hid'
    rcases hcases with rfl | rfl <;> rcases hcases' with rfl | rfl
    · exact absurd rfl hne
    · have ha0 : a = alloc0 := by
        have h := ha
        simp [heap, Heap.lookup, Heap.setAlloc] at h
        exact h.symm
      have ha1 : a' = alloc1 := by
        have h := ha'
        simp [heap, Heap.lookup, Heap.setAlloc] at h
        exact h.symm
      subst ha0; subst ha1
      have heq' : 1000 + i = 2000 + j := by
        simpa [placement, base0, base1] using heq
      have hi16 : i < 16 := by simpa [alloc0, extent] using hi
      have hj16 : j < 16 := by simpa [alloc1, extent] using hj
      omega
    · have ha0 : a = alloc1 := by
        have h := ha
        simp [heap, Heap.lookup, Heap.setAlloc] at h
        exact h.symm
      have ha1 : a' = alloc0 := by
        have h := ha'
        simp [heap, Heap.lookup, Heap.setAlloc] at h
        exact h.symm
      subst ha0; subst ha1
      have heq' : 2000 + i = 1000 + j := by
        simpa [placement, base0, base1] using heq
      have hi16 : i < 16 := by simpa [alloc1, extent] using hi
      have hj16 : j < 16 := by simpa [alloc0, extent] using hj
      omega
    · exact absurd rfl hne
  · intro id a hlive ha i hi
    have hcases : id = 0 ∨ id = 1 := by simpa [placement] using hlive
    rcases hcases with rfl | rfl
    · have ha' : a = alloc0 := by
        have h := ha
        simp [heap, Heap.lookup, Heap.setAlloc] at h
        exact h.symm
      rw [ha']
      rw [ha'] at hi
      change readByte mem (base0 + i) =
        if alloc0.init i = true then some (alloc0.bytes i) else none
      rw [readByte_mem_left (by simpa [alloc0, extent] using hi)]
      simp [alloc0]
    · have ha' : a = alloc1 := by
        have h := ha
        simp [heap, Heap.lookup, Heap.setAlloc] at h
        exact h.symm
      rw [ha']
      rw [ha'] at hi
      change readByte mem (base1 + i) =
        if alloc1.init i = true then some (alloc1.bytes i) else none
      rw [readByte_mem_right (by simpa [alloc1, extent] using hi)]
      simp [alloc1]

theorem noncontiguous_nodeValid : NodeValid heap nodes := by
  intro n hn
  have hcases : n = node0 ∨ n = node1 := by simpa [nodes] using hn
  intro l hl
  have hlalloc : l.alloc = n.alloc := by
    simp only [nodeFootprint, Footprint.mem_union, Footprint.mem_range_iff] at hl
    rcases hl with hh | hh
    · exact hh.1
    · exact hh.1
  have hlbound := nodeFootprint_within_record n hl
  have hoff : l.off < 16 := by
    have hlt : l.off < n.off + size := hlbound.2
    have hle : n.off + size ≤ 16 := by
      rcases hcases with rfl | rfl <;> decide
    exact Nat.lt_of_lt_of_le hlt hle
  rcases hcases with rfl | rfl
  · have hz : l.alloc = 0 := hlalloc
    refine ⟨alloc0, ?_, ?_⟩
    · rw [hz]
      simp [heap, Heap.lookup, Heap.setAlloc]
    · simpa [alloc0, extent] using hoff
  · have hz : l.alloc = 1 := hlalloc
    refine ⟨alloc1, ?_, ?_⟩
    · rw [hz]
      simp [heap, Heap.lookup, Heap.setAlloc]
    · simpa [alloc1, extent] using hoff

theorem noncontiguous_placedNonzero : PlacedNonzero placement nodes := by
  intro n hn
  have hcases : n = node0 ∨ n = node1 := by simpa [nodes] using hn
  rcases hcases with rfl | rfl <;> decide

theorem noncontiguous_codecPlacesOn : CodecPlacesOn codec placement nodes := by
  refine ⟨rfl, ?_, ?_⟩
  · decide
  · intro n hn
    have hcases : n = node0 ∨ n = node1 := by simpa [nodes] using hn
    rcases hcases with rfl | rfl <;> decide

theorem noncontiguous_listEnc :
    ListEnc codec placement (some node0) [payload0, payload1] nodes mem := by
  have htail : ListEnc codec placement (some node1) [payload1] [node1] mem := by
    refine ListEnc_cons_fold (bs := [0, 0, 0, 0, 0, 0, 0, 0]) (q := none) rfl ?_ ?_ ?_ ?_ ?_
    · decide
    · refine ⟨?_, ?_⟩ <;> decide
    · refine ⟨?_, ?_, ?_⟩
      · intro k hk
        rw [show (u32Bytes payload1)[k]'hk = (u32Bytes payload1).getD k 0 from u8_get_eq_getD hk]
        have hk4 : k < 4 := by
          have hlen : (u32Bytes payload1).length = 4 := by decide
          rw [hlen] at hk
          exact hk
        have hcases2 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hcases2 with rfl | rfl | rfl | rfl <;> decide
      · show (readBytes mem (placement.base 1 + (0 + nextOffset)) codec.width).bind codec.decode = some none
        decide
      · decide
    · simp [ListEnc]
    · decide
  refine ListEnc_cons_fold (bs := [208, 7, 0, 0, 0, 0, 0, 0]) (q := some node1)
    rfl ?_ ?_ ?_ htail ?_
  · decide
  · refine ⟨?_, ?_⟩ <;> decide
  · refine ⟨?_, ?_, ?_⟩
    · intro k hk
      rw [show (u32Bytes payload0)[k]'hk = (u32Bytes payload0).getD k 0 from u8_get_eq_getD hk]
      have hk4 : k < 4 := by
        have hlen : (u32Bytes payload0).length = 4 := by decide
        rw [hlen] at hk
        exact hk
      have hcases2 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hcases2 with rfl | rfl | rfl | rfl <;> decide
    · show (readBytes mem (placement.base 0 + (0 + nextOffset)) codec.width).bind codec.decode = some (some node1)
      decide
    · decide
  · decide

theorem noncontiguous_pre :
    ReversalPre codec placement heap node0 [payload0, payload1] nodes
      [.ptr (placement.base node0.alloc + node0.off)] mem 0 :=
  ⟨rfl, noncontiguous_placed, noncontiguous_listEnc, noncontiguous_nodeValid,
    noncontiguous_placedNonzero, noncontiguous_codecPlacesOn⟩

theorem noncontiguous_reverse_readFold :
    ∃ m : Mem,
      runFuel noCalls (2 * nodes.length + 3) emittedReverse
          (EntryState emittedReverse
            [.ptr (placement.base node0.alloc + node0.off)] mem 0) =
        some (.ret (some (.ptr (targetAddress placement (optHead nodes.reverse)))) m) ∧
      readPayloads (sourceMemOfMem codec placement m) nodes.reverse =
        some (payloadValues ([payload0, payload1] : List UInt32).reverse) ∧
      readSum (sourceMemOfMem codec placement m) nodes.reverse =
        (payloadValues ([payload0, payload1] : List UInt32).reverse).sum ∧
      readFold (2 ^ 32) 31 (sourceMemOfMem codec placement m) nodes.reverse =
        foldMod (2 ^ 32) 31 (payloadValues ([payload0, payload1] : List UInt32).reverse) ∧
      readFold (2 ^ 32) 31 (sourceMemOfMem codec placement m) nodes.reverse ≠
        foldMod (2 ^ 32) 31 (payloadValues ([payload0, payload1] : List UInt32)) := by
  obtain ⟨m, hrun, hrep, -⟩ :=
    reverse_run codec placement heap node0 [payload0, payload1] nodes
      [.ptr (placement.base node0.alloc + node0.off)] mem 0 noncontiguous_pre
  refine ⟨m, by simpa using hrun, readPayloads_listRep hrep,
    readSum_listRep hrep,
    readFold_listRep (modulus := 2 ^ 32) (mul := 31) hrep, ?_⟩
  rw [readFold_listRep (modulus := 2 ^ 32) (mul := 31) hrep]
  simpa [payloadValues, payload0, payload1] using (Ne.symm foldMod_order_regression.2.2)

/-! ## Axiom report -/

#print axioms payload0
#print axioms payload1
#print axioms base0
#print axioms base1
#print axioms extent
#print axioms node0
#print axioms node1
#print axioms nodes
#print axioms alloc0
#print axioms alloc1
#print axioms heap
#print axioms mem
#print axioms placement
#print axioms codec
#print axioms readByte_map_range
#print axioms readByte_map_range_none
#print axioms readByte_append_left
#print axioms readByte_append_right
#print axioms readByte_mem_left
#print axioms readByte_mem_right
#print axioms u8_get_eq_getD
#print axioms noncontiguous_placed
#print axioms noncontiguous_nodeValid
#print axioms readByte_map_range
#print axioms readByte_map_range_none
#print axioms readByte_append_left
#print axioms readByte_append_right
#print axioms readByte_mem_left
#print axioms readByte_mem_right
#print axioms u8_get_eq_getD
#print axioms noncontiguous_placedNonzero
#print axioms noncontiguous_codecPlacesOn
#print axioms noncontiguous_listEnc
#print axioms noncontiguous_pre
#print axioms noncontiguous_reverse_readFold
