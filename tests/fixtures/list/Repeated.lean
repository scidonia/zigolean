/-
The repeated-payload list fixture.

One live allocation at base `1000` carries two distinct nodes with the same
payload `7`, the first linking to the second and the second linking to null. The
codec recognizes the null encoding and both placed addresses. The reversal
preconditions hold, the emitted reversal runs, and the post's payload list is
`[7, 7]`, so the sum is `14` and the fold agrees with the original order's fold.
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

private def payload : UInt32 := 7

private def base : Nat := 1000

private def extent : Nat := 128

private def node0 : Loc := ⟨0, 0⟩

private def node1 : Loc := ⟨0, 64⟩

private def nodes : List Loc := [node0, node1]

private def alloc : Alloc where
  extent := extent
  bytes := fun i =>
    if i < 4 then [7, 0, 0, 0].getD i 0
    else if i < 8 then 0
    else if i < 16 then (natToBytes (base + 64) nextSize).getD (i - 8) 0
    else if i < 64 then 0
    else if i < 68 then [7, 0, 0, 0].getD (i - 64) 0
    else 0
  init := fun _ => true

private def heap : Heap :=
  Zigolean.Semantics.Model.Heap.setAlloc
    Zigolean.Semantics.Model.Heap.empty 0 alloc

private def mem : Mem :=
  (List.range extent).map (fun i => (base + i, alloc.bytes i))

private def placement : Placement := ⟨fun _ => base, [0]⟩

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

private theorem readByte_mem {j : Nat} (hj : j < extent) :
    readByte mem (base + j) = some (alloc.bytes j) := by
  show readByte ((List.range extent).map
      (fun k => (base + k, alloc.bytes k))) (base + j) = _
  exact readByte_map_range (List.range extent) base j alloc.bytes
    List.nodup_range (List.mem_range.mpr hj)

private theorem u8_get_eq_getD {l : List UInt8} {k : Nat} (hk : k < l.length) :
    l[k]'hk = l.getD k 0 := by
  induction l generalizing k with
  | nil => exact absurd hk (by simp)
  | cons a rest ih =>
      cases k with
      | zero => rfl
      | succ k => exact ih (by simpa using hk)

theorem repeated_placed : Placed heap placement mem := by
  refine ⟨?_, ?_, ?_⟩
  · intro id
    constructor
    · intro hid
      have hid0 : id = 0 := by simpa [placement] using hid
      refine ⟨alloc, ?_⟩
      rw [hid0]
      simp [heap, Heap.lookup, Heap.setAlloc]
    · rintro ⟨a, ha⟩
      have hid0 : id = 0 := by
        by_cases hne : id = 0
        · exact hne
        · exfalso
          have hnone : heap.lookup id = none := by
            simp [heap, Heap.lookup, Heap.setAlloc, Heap.empty, hne]
          rw [hnone] at ha
          cases ha
      rw [hid0]
      simp [placement]
  · intro id id' a a' hid hid' hne _ _ i _ j _
    have h0 : id = 0 := by simpa [placement] using hid
    have h0' : id' = 0 := by simpa [placement] using hid'
    exact absurd (h0.trans h0'.symm) hne
  · intro id a hlive ha i hi
    have hid0 : id = 0 := by simpa [placement] using hlive
    have ha' : a = alloc := by
      have h := ha
      rw [hid0] at h
      have h2 : alloc = a := by
        simpa [heap, Heap.lookup, Heap.setAlloc] using h
      exact h2.symm
    rw [hid0, ha']
    rw [ha'] at hi
    change readByte mem (base + i) =
      if alloc.init i = true then some (alloc.bytes i) else none
    rw [readByte_mem (by simpa [alloc] using hi)]
    simp [alloc]

theorem repeated_nodeValid : NodeValid heap nodes := by
  intro n hn
  have hcases : n = node0 ∨ n = node1 := by simpa [nodes] using hn
  intro l hl
  have hlalloc : l.alloc = n.alloc := by
    simp only [nodeFootprint, Footprint.mem_union, Footprint.mem_range_iff] at hl
    rcases hl with hh | hh
    · exact hh.1
    · exact hh.1
  have hlbound := nodeFootprint_within_record n hl
  have hz : l.alloc = 0 := by
    rw [hlalloc]
    rcases hcases with rfl | rfl <;> rfl
  have hlook : heap.lookup l.alloc = some alloc := by
    rw [hz]
    simp [heap, Heap.lookup, Heap.setAlloc]
  refine ⟨alloc, hlook, ?_⟩
  show l.off < alloc.extent
  have hlt : l.off < n.off + size := hlbound.2
  have hle : n.off + size ≤ alloc.extent := by
    rcases hcases with rfl | rfl <;> decide
  exact Nat.lt_of_lt_of_le hlt hle

theorem repeated_placedNonzero : PlacedNonzero placement nodes := by
  intro n hn
  have hcases : n = node0 ∨ n = node1 := by simpa [nodes] using hn
  rcases hcases with rfl | rfl <;> decide

theorem repeated_codecPlacesOn : CodecPlacesOn codec placement nodes := by
  refine ⟨rfl, ?_, ?_⟩
  · decide
  · intro n hn
    have hcases : n = node0 ∨ n = node1 := by simpa [nodes] using hn
    rcases hcases with rfl | rfl <;> decide

theorem repeated_listEnc :
    ListEnc codec placement (some node0) [payload, payload] nodes mem := by
  have htail : ListEnc codec placement (some node1) [payload] [node1] mem := by
    refine ListEnc_cons_fold (bs := [0, 0, 0, 0, 0, 0, 0, 0]) (q := none) rfl ?_ ?_ ?_ ?_ ?_
    · decide
    · refine ⟨?_, ?_⟩ <;> decide
    · refine ⟨?_, ?_, ?_⟩
      · intro k hk
        rw [show (u32Bytes payload)[k]'hk = (u32Bytes payload).getD k 0 from u8_get_eq_getD hk]
        have hk4 : k < 4 := by
          have hlen : (u32Bytes payload).length = 4 := by decide
          rw [hlen] at hk
          exact hk
        have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hcases with rfl | rfl | rfl | rfl <;> decide
      · show (readBytes mem (placement.base 0 + (64 + nextOffset)) codec.width).bind codec.decode = some none
        decide
      · decide
    · simp [ListEnc]
    · decide
  refine ListEnc_cons_fold (bs := [40, 4, 0, 0, 0, 0, 0, 0]) (q := some node1)
    rfl ?_ ?_ ?_ htail ?_
  · decide
  · refine ⟨?_, ?_⟩ <;> decide
  · refine ⟨?_, ?_, ?_⟩
    · intro k hk
      rw [show (u32Bytes payload)[k]'hk = (u32Bytes payload).getD k 0 from u8_get_eq_getD hk]
      have hk4 : k < 4 := by
        have hlen : (u32Bytes payload).length = 4 := by decide
        rw [hlen] at hk
        exact hk
      have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl <;> decide
    · show (readBytes mem (placement.base 0 + (0 + nextOffset)) codec.width).bind codec.decode = some (some node1)
      decide
    · decide
  · decide

theorem repeated_pre :
    ReversalPre codec placement heap node0 [payload, payload] nodes
      [.ptr (placement.base node0.alloc + node0.off)] mem 0 :=
  ⟨rfl, repeated_placed, repeated_listEnc, repeated_nodeValid,
    repeated_placedNonzero, repeated_codecPlacesOn⟩

theorem repeated_nodes_distinct : node0 ≠ node1 := by
  decide

theorem repeated_reverse_run :
    ∃ m : Mem,
      runFuel noCalls (2 * nodes.length + 3) emittedReverse
          (EntryState emittedReverse
            [.ptr (placement.base node0.alloc + node0.off)] mem 0) =
        some (.ret (some (.ptr (targetAddress placement (optHead nodes.reverse)))) m) ∧
      readPayloads (sourceMemOfMem codec placement m) nodes.reverse =
        some (payloadValues ([payload, payload] : List UInt32).reverse) ∧
      readSum (sourceMemOfMem codec placement m) nodes.reverse =
        (payloadValues ([payload, payload] : List UInt32).reverse).sum ∧
      readFold (2 ^ 32) 31 (sourceMemOfMem codec placement m) nodes.reverse =
        foldMod (2 ^ 32) 31 (payloadValues ([payload, payload] : List UInt32).reverse) ∧
      foldMod (2 ^ 32) 31 (payloadValues ([payload, payload] : List UInt32).reverse) =
        foldMod (2 ^ 32) 31 (payloadValues ([payload, payload] : List UInt32)) := by
  obtain ⟨m, hrun, hrep, -⟩ :=
    reverse_run codec placement heap node0 [payload, payload] nodes
      [.ptr (placement.base node0.alloc + node0.off)] mem 0 repeated_pre
  exact ⟨m, by simpa using hrun, readPayloads_listRep hrep,
    readSum_listRep hrep,
    readFold_listRep (modulus := 2 ^ 32) (mul := 31) hrep, rfl⟩

/-! ## Axiom report -/

#print axioms payload
#print axioms base
#print axioms extent
#print axioms node0
#print axioms node1
#print axioms nodes
#print axioms alloc
#print axioms heap
#print axioms mem
#print axioms placement
#print axioms codec
#print axioms readByte_map_range
#print axioms readByte_mem
#print axioms u8_get_eq_getD
#print axioms repeated_placed
#print axioms repeated_nodeValid
#print axioms readByte_map_range
#print axioms readByte_mem
#print axioms u8_get_eq_getD
#print axioms repeated_placedNonzero
#print axioms repeated_codecPlacesOn
#print axioms repeated_listEnc
#print axioms repeated_pre
#print axioms repeated_nodes_distinct
#print axioms repeated_reverse_run
