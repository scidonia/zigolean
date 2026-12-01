/-
Allocation identities, access modes, and slice descriptors: the interface the
runtime allocation model consumes.
-/

import Zigolean.Core.Ty

namespace Zigolean.Core

/-- Identity of a runtime allocation. -/
abbrev AllocId := Nat

/-- How a slice descriptor may be used. -/
inductive AccessMode where
  | readOnly
  | writable
deriving Repr, DecidableEq

/-- A slice descriptor: an allocation identity, a byte offset, a byte length,
and an access mode. -/
structure SliceDesc where
  alloc  : AllocId
  offset : Nat
  length : Nat
  mode   : AccessMode
deriving Repr, DecidableEq

/-- The slice type a descriptor presents. -/
def SliceDesc.ty : SliceDesc → Ty
  | ⟨_, _, _, .readOnly⟩ => .sliceConstU8
  | ⟨_, _, _, .writable⟩ => .sliceU8

/-- The largest `usize` value on the pinned 64-bit target. -/
def SliceDesc.maxUsize : Nat := 2 ^ 64 - 1

/-- Descriptor-local well-formedness: offset and length are representable at
`usize`, and the exclusive end is at most one-past the largest index. Logical
bounds against an allocation extent belong to the runtime allocation model. -/
def SliceDesc.wf (s : SliceDesc) : Bool :=
  decide (s.offset ≤ SliceDesc.maxUsize ∧
          s.length ≤ SliceDesc.maxUsize ∧
          s.offset + s.length ≤ 2 ^ 64)

end Zigolean.Core
