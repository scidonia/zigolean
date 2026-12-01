/-
Access: memory faults, checked read and write, and subslicing.
-/

import Zigolean.Semantics.Model.Heap
import Zigolean.Semantics.Model.Slice

namespace Zigolean.Semantics.Model

open Zigolean.Core

/-- The memory faults of the model. Execution embeds this type in its broader
fault type; no constructor is added here for arithmetic or control faults. -/
inductive MemFault where
  | deadAllocation
  | outOfBounds
  | uninitializedRead
  | readOnlyWrite
deriving Repr, DecidableEq

namespace Slice
/-- Dead allocation, then slice end within the allocation extent. -/
def boundsFault? (s : Slice) (h : Heap) : Option MemFault :=
  match h.lookup s.alloc with
  | none => some .deadAllocation
  | some a => if s.stop ≤ a.extent then none else some .outOfBounds
/-- Fault order: dead allocation, slice bounds, element index, then
initialisation. An empty slice has no element, so every index is out of
bounds and the byte map is never consulted. -/
def readFault? (s : Slice) (h : Heap) (i : Nat) : Option MemFault :=
  match s.boundsFault? h with
  | some f => some f
  | none =>
      if i < s.length then
        match h.lookup s.alloc with
        | some a => if a.init (s.offset + i) then none else some .uninitializedRead
        | none => some .deadAllocation
      else some .outOfBounds
/-- Fault order: dead allocation, slice bounds, element index, then access
mode. An empty slice is out of bounds at the index step. -/
def writeFault? (s : Slice) (h : Heap) (i : Nat) : Option MemFault :=
  match s.boundsFault? h with
  | some f => some f
  | none =>
      if i < s.length then
        if s.writable then none else some .readOnlyWrite
      else some .outOfBounds
def readableAt (s : Slice) (h : Heap) (i : Nat) : Bool := (s.readFault? h i).isNone
def writableAt (s : Slice) (h : Heap) (i : Nat) : Bool := (s.writeFault? h i).isNone
/-- Read one byte. The byte map is reached only on the no-fault branch, whose
`readFault?` result guarantees `i < s.length`. -/
def read? (s : Slice) (h : Heap) (i : Nat) : Except MemFault UInt8 :=
  match s.readFault? h i with
  | some f => .error f
  | none =>
      match h.lookup s.alloc with
      | some a => .ok (a.bytes (s.offset + i))
      | none => .error .deadAllocation
/-- Write one byte and initialize it in the heap. Any readable view of the same
allocation observes the value. -/
def write? (s : Slice) (h : Heap) (i : Nat) (v : UInt8) : Except MemFault Heap :=
  match s.writeFault? h i with
  | some f => .error f
  | none => .ok (h.setByte s.alloc (s.offset + i) v)
/-- Subslicing checks the parent's logical length only; the allocation extent
is an access check, so this operation needs no heap. Equal endpoints yield an
empty slice at `offset + lo`. -/
def subslice? (s : Slice) (lo hi : Nat) : Except MemFault Slice :=
  if s.subBounds lo hi then
    .ok ⟨s.alloc, s.offset + lo, hi - lo, s.mode⟩
  else .error .outOfBounds
end Slice

end Zigolean.Semantics.Model
