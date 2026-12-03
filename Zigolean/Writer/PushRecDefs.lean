import Zigolean.Semantics.Model.Access
import Zigolean.JsonSurface.Writer.Contract
import Zigolean.JsonSurface.DenoteExt.Machine

namespace Zigolean.Writer

open Zigolean.Core
open Zigolean.Semantics.Model
open Zigolean.JsonSurface.Writer (packedWord room)
open Zigolean.JsonSurface.DenoteExt (EEnv EValue)

/-- A byte cell inside element `i` of a pointer. -/
def InElem (p : PtrDesc) (i : Nat) (id : AllocId) (off : Nat) : Prop :=
  id = p.alloc ∧ p.offset + i * p.elem.bytes ≤ off ∧
    off < p.offset + i * p.elem.bytes + p.elem.bytes

/-- Two pointer elements occupy disjoint byte ranges. -/
def ElemDisjoint (p : PtrDesc) (i : Nat) (q : PtrDesc) (j : Nat) : Prop :=
  p.alloc ≠ q.alloc ∨
    p.offset + i * p.elem.bytes + p.elem.bytes ≤ q.offset + j * q.elem.bytes ∨
    q.offset + j * q.elem.bytes + q.elem.bytes ≤ p.offset + i * p.elem.bytes

/-- The count cell's byte range is outside the whole prefix range. -/
def PrefixDisjoint (rec cnt : PtrDesc) (k : Nat) : Prop :=
  rec.alloc ≠ cnt.alloc ∨ cnt.offset + cnt.elem.bytes ≤ rec.offset ∨
    rec.offset + k * rec.elem.bytes ≤ cnt.offset

/-- Two heaps agree on every byte and initialisation bit outside `excluded`. -/
def HeapFrame (h h' : Heap) (excluded : AllocId → Nat → Prop) : Prop :=
  (∀ id off, ¬ excluded id off → h'.byte? id off = h.byte? id off) ∧
  (∀ id off, ¬ excluded id off →
    Heap.initialized h' id off = Heap.initialized h id off)

/-- The tape's initialised prefix spells the word list `ws`. -/
def TapePrefix (h : Heap) (p : PtrDesc) (ws : List Nat) : Prop :=
  ∀ i, i < ws.length → Ptr.read? p h i = .ok (ws.getD i 0)

/-- The byte at position `j` of the little-endian word `v`. -/
def wordByte (v : Nat) (j : Nat) : UInt8 := UInt8.ofNat (v >>> (8 * j))

/-- The model's little-endian word read behind `Ptr.read?`. -/
def readBytes (h : Heap) (p : PtrDesc) (i : Nat) : Nat :=
  match h.lookup p.alloc with
  | some a => Ptr.bytesNat a (p.offset + i * p.elem.bytes) p.elem.bytes
  | none => 0

/-- The model's little-endian word store behind `Ptr.write?`. -/
def storeBytes (h : Heap) (p : PtrDesc) (i : Nat) (v : Nat) : Heap :=
  Ptr.storeLoop h p.alloc (p.offset + i * p.elem.bytes) v p.elem.bytes 0

/-- The five parameter bindings of the pinned writer. -/
def pushRecEnv (rec cnt : PtrDesc) (tag start stop : Nat) : EEnv :=
  [⟨0, .ptr rec, .const⟩, ⟨1, .ptr cnt, .const⟩,
   ⟨2, .scalar (.u64 (UInt64.ofNat tag)), .const⟩,
   ⟨3, .scalar (.u64 (UInt64.ofNat start)), .const⟩,
   ⟨4, .scalar (.u64 (UInt64.ofNat stop)), .const⟩]

/-- The writer's precondition, over the bound parameter environment and heap.
It contains only the writer's own obligations; the caller's span ordering and
input-length bounds are deliberately absent. -/
structure PushRecPre (env : EEnv) (h : Heap) (rec cnt : PtrDesc)
    (tag start stop k capacity : Nat) (ws : List Nat) : Prop where
  recVal : EEnv.lookup env 0 = some ⟨0, .ptr rec, .const⟩
  cntVal : EEnv.lookup env 1 = some ⟨1, .ptr cnt, .const⟩
  tagVal : EEnv.lookup env 2 = some ⟨2, .scalar (.u64 (UInt64.ofNat tag)), .const⟩
  startVal : EEnv.lookup env 3 = some ⟨3, .scalar (.u64 (UInt64.ofNat start)), .const⟩
  stopVal : EEnv.lookup env 4 = some ⟨4, .scalar (.u64 (UInt64.ofNat stop)), .const⟩
  recElem : rec.elem = .u64
  recMany : rec.many = true
  recWritable : rec.isConst = false
  cntElem : cnt.elem = .u64
  cntSingle : cnt.many = false
  cntWritable : cnt.isConst = false
  recAligned : rec.offset % 8 = 0
  cntAligned : cnt.offset % 8 = 0
  countValue : Ptr.read? cnt h 0 = .ok k
  countWritable : Ptr.writeFault? cnt h 0 = none
  roomBound : room k capacity
  tapeExtent : ∃ a, h.lookup rec.alloc = some a ∧
    rec.offset + capacity * rec.elem.bytes ≤ a.extent
  «prefix» : TapePrefix h rec ws
  prefixLen : ws.length = k
  slotDisjointCount : ElemDisjoint rec k cnt 0
  prefixDisjointCount : PrefixDisjoint rec cnt k
  castDefined : k < 2 ^ 64
  incrementDefined : k + 1 ≤ Ty.maxValue .u64
  tagFits : tag < 2 ^ 4
  startFits : start < 2 ^ 30
  stopFits : stop < 2 ^ 30

/-- The writer's postcondition: the count advanced, the prefix now ends in the
packed record, and every byte and initialisation bit outside the written slot
and count cell is unchanged. -/
structure PushRecPost (h h' : Heap) (rec cnt : PtrDesc)
    (tag start stop k : Nat) (ws : List Nat) : Prop where
  countAdvanced : Ptr.read? cnt h' 0 = .ok (k + 1)
  prefixRecords : TapePrefix h' rec (ws ++ [packedWord tag start stop])
  frame : HeapFrame h h'
    (fun id off => InElem rec k id off ∨ InElem cnt 0 id off)

end Zigolean.Writer
