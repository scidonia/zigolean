/-
The empty list fixture.

An empty allocation, its placement with no bytes, and a codec that rejects every
field. The read view's nil branch holds, the payload traversal returns the empty
list, and the sum and order-sensitive fold are zero. The empty list is outside
the reversal contract family, so this fixture states the representation and the
read view at that shape and claims no reachable reversal run.
-/

import Zigolean.Representation.Consumer
import Zigolean.Surface.Record

open Zigolean.Core
open Zigolean.Memory
open Zigolean.Semantics.Model (Heap Alloc)
open Zigolean.Lowering.Rel (Placement Placed)
open LeanLLVM (Mem readByte)
open Zigolean.Representation
open Zigolean.Representation.Consumer
open Zigolean.Surface.Record

private def emptyAlloc : Alloc where
  extent := 0
  bytes := fun _ => 0
  init := fun _ => false

private def emptyHeap : Heap :=
  Zigolean.Semantics.Model.Heap.setAlloc
    Zigolean.Semantics.Model.Heap.empty 0 emptyAlloc

private def emptyMem : Mem := []

private def emptyPlacement : Placement := ⟨fun _ => 0, [0]⟩

private def emptyCodec : PointerCodec where
  width := nextSize
  decode := fun _ => none

theorem empty_placed : Placed emptyHeap emptyPlacement emptyMem := by
  refine ⟨?_, ?_, ?_⟩
  · intro id
    constructor
    · intro hid
      have hid0 : id = 0 := by simpa [emptyPlacement] using hid
      refine ⟨emptyAlloc, ?_⟩
      rw [hid0]
      simp [emptyHeap, Heap.lookup, Heap.setAlloc]
    · rintro ⟨a, ha⟩
      have hid0 : id = 0 := by
        by_cases hne : id = 0
        · exact hne
        · exfalso
          have hnone : emptyHeap.lookup id = none := by
            simp [emptyHeap, Heap.lookup, Heap.setAlloc, Heap.empty, hne]
          rw [hnone] at ha
          cases ha
      rw [hid0]
      simp [emptyPlacement]
  · intro id id' a a' hid hid' hne _ _ i _ j _
    have h0 : id = 0 := by simpa [emptyPlacement] using hid
    have h0' : id' = 0 := by simpa [emptyPlacement] using hid'
    exact absurd (h0.trans h0'.symm) hne
  · intro id a hlive ha i hi
    have hid0 : id = 0 := by simpa [emptyPlacement] using hlive
    have ha' : a = emptyAlloc := by
      have h := ha
      rw [hid0] at h
      have h2 : emptyAlloc = a := by
        simpa [emptyHeap, Heap.lookup, Heap.setAlloc] using h
      exact h2.symm
    rw [hid0, ha']
    change readByte emptyMem (0 + i) =
      if emptyAlloc.init i = true then some (emptyAlloc.bytes i) else none
    simp [emptyAlloc, emptyMem, readByte]

theorem empty_listRep :
    (ListRep none [] []).holds
      (sourceMemOfMem emptyCodec emptyPlacement emptyMem) :=
  (ListRep_nil_holds _).mpr trivial

theorem empty_readView :
    (ReadView none [] []).holds
      (sourceMemOfMem emptyCodec emptyPlacement emptyMem) :=
  (ReadView_nil_holds _).mpr trivial

theorem empty_readPayloads :
    readPayloads (sourceMemOfMem emptyCodec emptyPlacement emptyMem) [] = some [] := rfl

theorem empty_readSum :
    readSum (sourceMemOfMem emptyCodec emptyPlacement emptyMem) [] = 0 := rfl

theorem empty_fold :
    foldMod (2 ^ 32) 31 ([] : List Nat) = 0 := rfl

theorem empty_sum_agrees :
    readSum (sourceMemOfMem emptyCodec emptyPlacement emptyMem) [] =
      (payloadValues ([] : List UInt32)).sum := rfl

/-! ## Axiom report -/

#print axioms emptyAlloc
#print axioms emptyHeap
#print axioms emptyMem
#print axioms emptyPlacement
#print axioms emptyCodec
#print axioms empty_placed
#print axioms empty_listRep
#print axioms empty_readView
#print axioms empty_readPayloads
#print axioms empty_readSum
#print axioms empty_fold
#print axioms empty_sum_agrees
