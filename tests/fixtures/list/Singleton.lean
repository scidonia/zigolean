/-
The singleton list fixture.

One live node allocation at base `1000` carries the payload `42` and a null link
encoding, and the codec recognizes the null encoding and the node's placed
address. The reversal preconditions hold, the emitted reversal runs on the
singleton, and the consumer's traversal, sum, and fold read the post's payload.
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

private def payload : UInt32 := 42

private def base : Nat := 1000

private def extent : Nat := 32

private def node : Loc := ⟨0, 0⟩

private def nodeAlloc : Alloc where
  extent := extent
  bytes := fun i =>
    if i < 4 then [42, 0, 0, 0].getD i 0 else 0
  init := fun _ => true

private def heap : Heap :=
  Zigolean.Semantics.Model.Heap.setAlloc
    Zigolean.Semantics.Model.Heap.empty 0 nodeAlloc

private def mem : Mem :=
  (List.range extent).map (fun i => (base + i, nodeAlloc.bytes i))

private def placement : Placement := ⟨fun _ => base, [0]⟩

private def codec : PointerCodec where
  width := nextSize
  decode := fun bs =>
    if bytesToNat bs = targetAddress placement none then some none
    else if bytesToNat bs = targetAddress placement (some node) then some (some node)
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
    readByte mem (base + j) = some (nodeAlloc.bytes j) := by
  show readByte ((List.range extent).map
      (fun k => (base + k, nodeAlloc.bytes k))) (base + j) = _
  exact readByte_map_range (List.range extent) base j nodeAlloc.bytes
    List.nodup_range (List.mem_range.mpr hj)

private theorem u8_get_eq_getD {l : List UInt8} {k : Nat} (hk : k < l.length) :
    l[k]'hk = l.getD k 0 := by
  induction l generalizing k with
  | nil => exact absurd hk (by simp)
  | cons a rest ih =>
      cases k with
      | zero => rfl
      | succ k => exact ih (by simpa using hk)

theorem singleton_placed : Placed heap placement mem := by
  refine ⟨?_, ?_, ?_⟩
  · intro id
    constructor
    · intro hid
      have hid0 : id = 0 := by simpa [placement] using hid
      refine ⟨nodeAlloc, ?_⟩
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
    have ha' : a = nodeAlloc := by
      have h := ha
      rw [hid0] at h
      have h2 : nodeAlloc = a := by
        simpa [heap, Heap.lookup, Heap.setAlloc] using h
      exact h2.symm
    rw [hid0, ha']
    rw [ha'] at hi
    change readByte mem (base + i) =
      if nodeAlloc.init i = true then some (nodeAlloc.bytes i) else none
    rw [readByte_mem (by simpa [nodeAlloc] using hi)]
    simp [nodeAlloc]

theorem singleton_nodeValid : NodeValid heap [node] := by
  intro n hn
  have hcases : n = node := by simpa using hn
  subst hcases
  intro l hl
  have hlalloc : l.alloc = 0 := by
    simp only [nodeFootprint, Footprint.mem_union, Footprint.mem_range_iff] at hl
    rcases hl with hh | hh
    · exact hh.1
    · exact hh.1
  have hlbound := nodeFootprint_within_record node hl
  have hlook : heap.lookup l.alloc = some nodeAlloc := by
    have hz : l.alloc = 0 := hlalloc
    rw [hz]
    simp [heap, Heap.lookup, Heap.setAlloc]
  refine ⟨nodeAlloc, hlook, ?_⟩
  show l.off < nodeAlloc.extent
  have hlt : l.off < node.off + size := hlbound.2
  have hle : node.off + size ≤ nodeAlloc.extent := by decide
  exact Nat.lt_of_lt_of_le hlt hle

theorem singleton_placedNonzero : PlacedNonzero placement [node] := by
  intro n hn
  have hcases : n = node := by simpa using hn
  subst hcases
  decide

theorem singleton_codecPlacesOn : CodecPlacesOn codec placement [node] := by
  refine ⟨rfl, ?_, ?_⟩
  · decide
  · intro n hn
    have hcases : n = node := by simpa using hn
    subst hcases
    decide

theorem singleton_listEnc :
    ListEnc codec placement (some node) [payload] [node] mem := by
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
    · show (readBytes mem (placement.base 0 + (0 + nextOffset)) codec.width).bind codec.decode = some none
      decide
    · decide
  · simp [ListEnc]
  · decide

theorem singleton_pre :
    ReversalPre codec placement heap node [payload] [node]
      [.ptr (placement.base node.alloc + node.off)] mem 0 :=
  ⟨rfl, singleton_placed, singleton_listEnc, singleton_nodeValid,
    singleton_placedNonzero, singleton_codecPlacesOn⟩

theorem singleton_reverse_run :
    ∃ m : Mem,
      runFuel noCalls (2 * ([node] : List Loc).length + 3) emittedReverse
          (EntryState emittedReverse
            [.ptr (placement.base node.alloc + node.off)] mem 0) =
        some (.ret (some (.ptr (targetAddress placement
          (optHead ([node] : List Loc).reverse)))) m) ∧
      readPayloads (sourceMemOfMem codec placement m) [node] =
        some (payloadValues [payload]) ∧
      readSum (sourceMemOfMem codec placement m) [node] =
        (payloadValues [payload]).sum ∧
      readFold (2 ^ 32) 31 (sourceMemOfMem codec placement m) [node] =
        foldMod (2 ^ 32) 31 (payloadValues [payload]) := by
  obtain ⟨m, hrun, hrep, -⟩ :=
    reverse_run codec placement heap node [payload] [node]
      [.ptr (placement.base node.alloc + node.off)] mem 0 singleton_pre
  have hrep' : (ListRep (some node) [payload] [node]).holds
      (sourceMemOfMem codec placement m) := by
    simpa [optHead] using hrep
  exact ⟨m, by simpa using hrun, readPayloads_listRep hrep',
    readSum_listRep hrep',
    readFold_listRep (modulus := 2 ^ 32) (mul := 31) hrep'⟩

/-! ## Axiom report -/

#print axioms payload
#print axioms base
#print axioms extent
#print axioms node
#print axioms nodeAlloc
#print axioms heap
#print axioms mem
#print axioms placement
#print axioms codec
#print axioms readByte_map_range
#print axioms readByte_mem
#print axioms u8_get_eq_getD
#print axioms singleton_placed
#print axioms singleton_nodeValid
#print axioms readByte_map_range
#print axioms readByte_mem
#print axioms u8_get_eq_getD
#print axioms singleton_placedNonzero
#print axioms singleton_codecPlacesOn
#print axioms singleton_listEnc
#print axioms singleton_pre
#print axioms singleton_reverse_run
