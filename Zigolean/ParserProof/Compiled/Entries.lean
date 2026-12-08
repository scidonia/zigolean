/-
# Entry-buffer representation, stand-in producer, and modeled consumer

This module proves one producer→consumer `ep[k]` access over the repository's
allocation-based heap model: the geometry and content representation of the
compiled `uint32_t` entry buffer, a Lean stand-in producer that writes the
published positions and the eight `n` sentinels through `Ptr.write?`, and the
modeled consumer load `Ptr.read?` at `base + 4*k`.

## Boundary

The producer here is a **stand-in** written in Lean. It is not Stream B's
production source and it says nothing about the compiled C emitter
`entry_auto`/POS8/B8/B3. The real producer's obligations are to discharge
`EntriesPre` and to write exactly the byte region this stand-in writes; that
discharge is Q8/Q5 work outside this module.

No claim is made for any of the following:

- `MemSafe`, `NoMemFault`, `ReachesNormal`, or walk-level safety.
- A `CompiledStep` cursor bound. The per-index read facts on `[K, K+8)` are not
  a cursor invariant, and Q2's exact consumer bound is not proved.
- `FlatStaging`, `StageRun`, a `Spec`-level producer theorem, or a Q8
  discharge; Q8's list-equality half is a hypothesis of the bridge theorems.
- Compiler/LLVM refinement, link evidence, cross-model whole-JSON safety, or
  any claim about the unread tail `[K+8, cap)`.
- `Slice` lemmas on the `ep` path: `ep` is a many-item `u32` pointer, not a
  byte slice.

`Ptr`, `storeBytes`, `TapePrefix`, `HeapFrame`, and `InElem` are reused from
the existing model. The representation claims no content over `[K+8, cap)`;
the writable field only records that the allocation extends over that region.
The read-prefix-plus-sentinel shape carries the whole post-state's content.

## Proof structure

The store-loop inductions of `Zigolean/Writer/PushRecProof.lean` are `private`,
so they are copied below, adapted from the `u64`/8 shape to the `u32`/4
wrappers this module uses. The stand-in producer is proved by induction on
the published list and on the sentinel count; the consumer facts are read off
the representation. The `#print axioms` lines at the end are the assumption
census the repository convention requires.
-/
import Zigolean.Semantics.Model.Access
import Zigolean.Semantics.Exec.MemSafe
import Zigolean.Writer.PushRecDefs
import Zigolean.ParserProof.Stage1.Defs
import Zigolean.ParserProof.Stage1.StageContract
import Zigolean.ReleaseFast.Staging.Run

set_option autoImplicit false

namespace Zigolean.ParserProof.Compiled

open Zigolean.Core
open Zigolean.Semantics.Model
open Zigolean.Semantics.Exec
open Zigolean.Writer
open Zigolean.ParserProof.Stage1
open Zigolean.ReleaseFast.Staging

/-! ## Representation -/

/-- The geometry and arithmetic half of the entry-buffer representation. -/
structure EntriesGeom (h : Heap) (p : PtrDesc) (cap n : Nat) (xs : List Nat) : Prop where
  elem_u32 : p.elem = .u32
  many : p.many = true
  writableDesc : p.isConst = false
  aligned4 : p.offset % 4 = 0
  aligned16 : p.offset % 16 = 0
  live : ∃ a : Alloc, h.lookup p.alloc = some a
  extent : ∀ a : Alloc, h.lookup p.alloc = some a →
    p.offset + cap * p.elem.bytes ≤ a.extent
  capacity : cap = blockCount n * 64 + 8
  fit : xs.length + 8 ≤ cap
  countLe : xs.length ≤ n
  valuesLt : ∀ k, k < xs.length → xs.getD k 0 < n
  nBound : n < 2 ^ 32

/-- The producer's pre-state: geometry, the 2^30 input bound, and write
fault-freedom. It carries no initialization claim and no successful load. -/
structure EntriesPre (h : Heap) (p : PtrDesc) (cap n : Nat) (xs : List Nat) : Prop where
  geom : EntriesGeom h p cap n xs
  nBound30 : n < 2 ^ 30
  writeFaults : ∀ k, k < xs.length + 8 → Ptr.writeFault? p h k = none

/-- The post-state the consumer may rely on. `K` is `xs.length`, the published
count. No content is claimed about the tail `[xs.length + 8, cap)`. -/
structure EntriesRep (h : Heap) (p : PtrDesc) (cap n : Nat) (xs : List Nat) : Prop where
  geom : EntriesGeom h p cap n xs
  «prefix» : TapePrefix h p xs
  sentinel : ∀ k, xs.length ≤ k → k < xs.length + 8 → Ptr.read? p h k = .ok n
  writable : ∀ k, k < cap → Ptr.writeFault? p h k = none

/-! ## Stand-in producer -/

def writeEntries (p : PtrDesc) (h : Heap) (i : Nat) (xs : List Nat) : Except MemFault Heap :=
  match xs with
  | [] => .ok h
  | v :: vs =>
      match Ptr.write? p h i v with
      | .ok h' => writeEntries p h' (i + 1) vs
      | .error f => .error f

def writeSentinels (p : PtrDesc) (h : Heap) (start n : Nat) : Nat → Except MemFault Heap
  | 0 => .ok h
  | j + 1 =>
      match Ptr.write? p h (start + j) n with
      | .ok h' => writeSentinels p h' start n j
      | .error f => .error f

/-- The stand-in producer: write the published positions at `[0, K)`, then the
eight sentinels at `[K, K+8)`. This is not Stream B's production source. -/
def flatProducer (p : PtrDesc) (h : Heap) (n : Nat) (xs : List Nat) : Except MemFault Heap :=
  match writeEntries p h 0 xs with
  | .ok h' => writeSentinels p h' xs.length n 8
  | .error f => .error f

/-- The entry-write step's post-relation: the slots read back and the byte
frame is the concatenated element region. -/
structure WordsRun (p : PtrDesc) (h h' : Heap) (i : Nat) (xs : List Nat) : Prop where
  reads : ∀ k, k < xs.length → Ptr.read? p h' (i + k) = .ok (xs.getD k 0)
  liveExtent : ∀ a : Alloc, h.lookup p.alloc = some a →
    ∃ a' : Alloc, h'.lookup p.alloc = some a' ∧ a'.extent = a.extent
  writeFault_eq : ∀ j, Ptr.writeFault? p h' j = Ptr.writeFault? p h j
  frame : HeapFrame h h' (fun id off => id = p.alloc ∧
    p.offset + i * p.elem.bytes ≤ off ∧
    off < p.offset + (i + xs.length) * p.elem.bytes)

/-! ## Consumer -/

def flatEpLoad (p : PtrDesc) (h : Heap) (n k : Nat) : Option Nat :=
  match Ptr.read? p h k with
  | .ok v => if v < n then some v else none
  | .error _ => none

/-! ## Witness fixtures -/

def epWitnessSlot (xs : List Nat) (n k : Nat) : Nat :=
  if k < xs.length then xs.getD k 0 else n

def epWitnessAlloc (n : Nat) (xs : List Nat) : Alloc where
  extent := 4 * (blockCount n * 64 + 8)
  bytes := fun off => wordByte (epWitnessSlot xs n (off / 4)) (off % 4)
  init := fun off => decide (off < 4 * (blockCount n * 64 + 8))

def epWitnessHeap (n : Nat) (xs : List Nat) : Heap :=
  Heap.setAlloc Heap.empty 0 (epWitnessAlloc n xs)

def epWitnessPtr (n : Nat) : PtrDesc := ⟨0, 0, .u32, false, true⟩

def wrongStridePtr (n : Nat) : PtrDesc := ⟨0, 0, .u64, false, true⟩

def epPreAlloc (n : Nat) : Alloc where
  extent := 4 * (blockCount n * 64 + 8)
  bytes := fun _ => 0
  init := fun _ => false

def epPreHeap (n : Nat) : Heap := Heap.setAlloc Heap.empty 0 (epPreAlloc n)

/-! ## Copied byte and store-loop helpers

The inductions below are the store-loop facts proved `private` in
`Zigolean/Writer/PushRecProof.lean`. The general helpers are copied, and the
`u32`/4 wrappers are adapted from that module's `private` inductions, because
they are not importable. -/

private theorem lookup_setByte_self (h : Heap) (id : AllocId) (i : Nat) (v : UInt8) :
    (h.setByte id i v).lookup id = (h.lookup id).map (fun a => a.setByte i v) := by
  cases hlook : h.allocs id with
  | none => simp [Heap.setByte, Heap.lookup, hlook]
  | some a => simp [Heap.setByte, Heap.lookup, Heap.setAlloc, hlook]

private theorem lookup_setByte_of_ne (h : Heap) {id id' : AllocId} (hne : id' ≠ id)
    (i : Nat) (v : UInt8) :
    (h.setByte id i v).lookup id' = h.lookup id' := by
  unfold Heap.setByte Heap.lookup Heap.setAlloc
  cases h.allocs id with
  | none => simp [Heap.lookup]
  | some a => simp [hne]

private theorem byte?_setByte_self (h : Heap) (id : AllocId) (i : Nat) (v : UInt8) :
    (h.setByte id i v).byte? id i =
      (h.lookup id).bind (fun a => if a.inBounds i then some v else none) := by
  cases hlook : h.allocs id with
  | none => simp [Heap.byte?, Heap.setByte, Heap.lookup, hlook]
  | some a =>
      simp [Heap.byte?, Heap.setByte, Heap.lookup, Heap.setAlloc, hlook,
        Alloc.setByte, Alloc.inBounds]

private theorem byte?_setByte_of_ne (h : Heap) {id id' : AllocId} (hne : id' ≠ id)
    (i j : Nat) (v : UInt8) :
    (h.setByte id i v).byte? id' j = h.byte? id' j := by
  unfold Heap.byte?
  rw [lookup_setByte_of_ne h hne i v]

private theorem byte?_setByte_of_off_ne (h : Heap) (id : AllocId) (i j : Nat) (v : UInt8)
    (hne : j ≠ i) :
    (h.setByte id i v).byte? id j = h.byte? id j := by
  cases hlook : h.allocs id with
  | none => simp [Heap.byte?, Heap.setByte, Heap.lookup, hlook]
  | some a =>
      simp [Heap.byte?, Heap.setByte, Heap.lookup, Heap.setAlloc, hlook,
        Alloc.setByte, Alloc.inBounds, hne]

private theorem initialized_setByte_self (h : Heap) (id : AllocId) (i : Nat) (v : UInt8)
    (a : Alloc) (hl : h.lookup id = some a) (hi : i < a.extent) :
    (h.setByte id i v).initialized id i = true := by
  unfold Heap.initialized Heap.setByte
  rw [hl]
  simp [Heap.lookup, Heap.setAlloc, Alloc.setByte, Alloc.readable, Alloc.inBounds, hi]

private theorem initialized_setByte_of_ne (h : Heap) {id id' : AllocId} (hne : id' ≠ id)
    (i j : Nat) (v : UInt8) :
    (h.setByte id i v).initialized id' j = h.initialized id' j := by
  unfold Heap.initialized
  rw [lookup_setByte_of_ne h hne i v]

private theorem initialized_setByte_of_off_ne (h : Heap) (id : AllocId) (i j : Nat)
    (v : UInt8) (hne : j ≠ i) :
    (h.setByte id i v).initialized id j = h.initialized id j := by
  cases hlook : h.allocs id with
  | none => simp [Heap.initialized, Heap.setByte, Heap.lookup, hlook]
  | some a =>
      simp [Heap.initialized, Heap.setByte, Heap.lookup, Heap.setAlloc, hlook,
        Alloc.setByte, Alloc.readable, Alloc.inBounds, hne]

private theorem uninit?_eq_none_iff (a : Alloc) (base n : Nat) :
    Ptr.uninit? a base n = none ↔ ∀ j, j < n → a.readable (base + j) = true := by
  induction n with
  | zero => simp [Ptr.uninit?]
  | succ n ih =>
      simp only [Ptr.uninit?]
      by_cases h : a.readable (base + n) = true
      · rw [if_pos h, ih]
        constructor
        · intro hall j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · exact hall j hj
          · exact h
        · intro hall j hj
          exact hall j (Nat.lt_succ_of_lt hj)
      · rw [if_neg h]
        constructor
        · intro hnone
          simp at hnone
        · intro hall
          exact absurd (hall n (Nat.lt_succ_self n)) h

private theorem bytesNat_congr (a a' : Alloc) (base n : Nat)
    (h : ∀ j, j < n → a'.bytes (base + j) = a.bytes (base + j)) :
    Ptr.bytesNat a' base n = Ptr.bytesNat a base n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [Ptr.bytesNat, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)),
        h n (Nat.lt_succ_self n)]

private theorem lookup_setByte_extent (h : Heap) (idStore id : AllocId) (i : Nat)
    (v : UInt8) (a' : Alloc) (hl : (h.setByte idStore i v).lookup id = some a') :
    ∃ a, h.lookup id = some a ∧ a'.extent = a.extent := by
  by_cases hid : id = idStore
  · subst idStore
    rw [lookup_setByte_self h id i v] at hl
    match hlook : h.lookup id with
    | none =>
        rw [hlook] at hl
        simp at hl
    | some a =>
        rw [hlook] at hl
        simp only [Option.map_some, Option.some.injEq] at hl
        refine ⟨a, ?_, ?_⟩
        · simp [hlook]
        · rw [← hl]
          rfl
  · rw [lookup_setByte_of_ne h hid i v] at hl
    exact ⟨a', hl, rfl⟩

private theorem storeLoop_byte?_frame_aux :
    (m : Nat) → ∀ (h : Heap) (alloc : AllocId) (base v n k : Nat) (id : AllocId) (off : Nat),
      n - k = m → ¬ (id = alloc ∧ base + k ≤ off ∧ off < base + n) →
      (Ptr.storeLoop h alloc base v n k).byte? id off = h.byte? id off
  | 0, h, alloc, base, v, n, k, id, off, hm, hnot => by
      have hle : n ≤ k := by omega
      rw [Ptr.storeLoop.eq_def, if_neg (by omega : ¬ k < n)]
  | m + 1, h, alloc, base, v, n, k, id, off, hm, hnot => by
      have hlt : k < n := by omega
      rw [Ptr.storeLoop.eq_def, if_pos hlt]
      rw [storeLoop_byte?_frame_aux m
        (h.setByte alloc (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k)))) alloc base v n (k + 1)
        id off (by omega) (by
          intro hw
          exact hnot ⟨hw.1, by omega, hw.2.2⟩)]
      by_cases hid : id = alloc
      · subst id
        have hoff : off ≠ base + k := by
          intro hoff
          exact hnot ⟨rfl, by omega, by omega⟩
        exact byte?_setByte_of_off_ne h alloc (base + k) off
          (UInt8.ofNat (Nat.shiftRight v (8 * k))) hoff
      · exact byte?_setByte_of_ne h hid (base + k) off
          (UInt8.ofNat (Nat.shiftRight v (8 * k)))

private theorem storeLoop_byte?_frame (h : Heap) (alloc : AllocId) (base v n k : Nat)
    (id : AllocId) (off : Nat)
    (hnot : ¬ (id = alloc ∧ base + k ≤ off ∧ off < base + n)) :
    (Ptr.storeLoop h alloc base v n k).byte? id off = h.byte? id off :=
  storeLoop_byte?_frame_aux (n - k) h alloc base v n k id off rfl hnot

private theorem storeLoop_initialized_frame_aux :
    (m : Nat) → ∀ (h : Heap) (alloc : AllocId) (base v n k : Nat) (id : AllocId) (off : Nat),
      n - k = m → ¬ (id = alloc ∧ base + k ≤ off ∧ off < base + n) →
      (Ptr.storeLoop h alloc base v n k).initialized id off = h.initialized id off
  | 0, h, alloc, base, v, n, k, id, off, hm, hnot => by
      have hle : n ≤ k := by omega
      rw [Ptr.storeLoop.eq_def, if_neg (by omega : ¬ k < n)]
  | m + 1, h, alloc, base, v, n, k, id, off, hm, hnot => by
      have hlt : k < n := by omega
      rw [Ptr.storeLoop.eq_def, if_pos hlt]
      rw [storeLoop_initialized_frame_aux m
        (h.setByte alloc (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k)))) alloc base v n (k + 1)
        id off (by omega) (by
          intro hw
          exact hnot ⟨hw.1, by omega, hw.2.2⟩)]
      by_cases hid : id = alloc
      · subst id
        have hoff : off ≠ base + k := by
          intro hoff
          exact hnot ⟨rfl, by omega, by omega⟩
        exact initialized_setByte_of_off_ne h alloc (base + k) off
          (UInt8.ofNat (Nat.shiftRight v (8 * k))) hoff
      · exact initialized_setByte_of_ne h hid (base + k) off
          (UInt8.ofNat (Nat.shiftRight v (8 * k)))

private theorem storeLoop_initialized_frame (h : Heap) (alloc : AllocId) (base v n k : Nat)
    (id : AllocId) (off : Nat)
    (hnot : ¬ (id = alloc ∧ base + k ≤ off ∧ off < base + n)) :
    (Ptr.storeLoop h alloc base v n k).initialized id off = h.initialized id off :=
  storeLoop_initialized_frame_aux (n - k) h alloc base v n k id off rfl hnot

private theorem storeLoop_extent_aux :
    (m : Nat) → ∀ (h : Heap) (alloc : AllocId) (base v n k : Nat) (id : AllocId) (a' : Alloc),
      n - k = m → (Ptr.storeLoop h alloc base v n k).lookup id = some a' →
      ∃ a, h.lookup id = some a ∧ a'.extent = a.extent
  | 0, h, alloc, base, v, n, k, id, a', hm, hl => by
      have hle : n ≤ k := by omega
      rw [Ptr.storeLoop.eq_def, if_neg (by omega : ¬ k < n)] at hl
      exact ⟨a', hl, rfl⟩
  | m + 1, h, alloc, base, v, n, k, id, a', hm, hl => by
      have hlt : k < n := by omega
      rw [Ptr.storeLoop.eq_def, if_pos hlt] at hl
      rcases storeLoop_extent_aux m
        (h.setByte alloc (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k)))) alloc base v n (k + 1)
        id a' (by omega) hl with ⟨a'', hl'', hext⟩
      rcases lookup_setByte_extent h alloc id (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k))) a'' hl''
        with ⟨a, hla, hext2⟩
      exact ⟨a, hla, hext.trans hext2⟩

private theorem storeLoop_extent (h : Heap) (alloc : AllocId) (base v n k : Nat)
    (id : AllocId) (a' : Alloc)
    (hl : (Ptr.storeLoop h alloc base v n k).lookup id = some a') :
    ∃ a, h.lookup id = some a ∧ a'.extent = a.extent :=
  storeLoop_extent_aux (n - k) h alloc base v n k id a' rfl hl

private theorem storeLoop_byte?_write_aux :
    (m : Nat) → ∀ (h : Heap) (alloc : AllocId) (base v n k : Nat) (off : Nat),
      n - k = m → base + k ≤ off → off < base + n →
      (∃ a, h.lookup alloc = some a) →
      (∀ a, h.lookup alloc = some a → off < a.extent) →
      (Ptr.storeLoop h alloc base v n k).byte? alloc off = some (wordByte v (off - base))
  | 0, h, alloc, base, v, n, k, off, hm, hlo, hhi, hlive, hext => by
      have hle : n ≤ k := by omega
      omega
  | m + 1, h, alloc, base, v, n, k, off, hm, hlo, hhi, hlive, hext => by
      have hlt : k < n := by omega
      rw [Ptr.storeLoop.eq_def, if_pos hlt]
      by_cases hoff : off = base + k
      · subst hoff
        rw [storeLoop_byte?_frame (h := h.setByte alloc (base + k)
              (UInt8.ofNat (Nat.shiftRight v (8 * k)))) (alloc := alloc)
          (base := base) (v := v) (n := n) (k := k + 1) (id := alloc) (off := base + k)
          (by omega)]
        rw [byte?_setByte_self]
        rcases hlive with ⟨a, ha⟩
        have hin : a.inBounds (base + k) = true := by
          have hlt' := hext a ha
          simpa [Alloc.inBounds] using hlt'
        rw [ha]
        simp only [Option.bind_some]
        rw [if_pos hin]
        congr 1
        simp [wordByte, Nat.add_sub_cancel_left, Nat.shiftRight_eq']
      · have hoff' : base + (k + 1) ≤ off := by omega
        exact storeLoop_byte?_write_aux m
          (h.setByte alloc (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k))))
          alloc base v n (k + 1) off (by omega) hoff' hhi
          (by
            rcases hlive with ⟨a, ha⟩
            exact ⟨a.setByte (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k))),
              by
                rw [lookup_setByte_self h alloc (base + k)
                  (UInt8.ofNat (Nat.shiftRight v (8 * k))), ha]
                rfl⟩)
          (by
            intro a' ha'
            rcases hlive with ⟨a, ha⟩
            rw [lookup_setByte_self h alloc (base + k)
              (UInt8.ofNat (Nat.shiftRight v (8 * k))), ha] at ha'
            simp only [Option.map_some, Option.some.injEq] at ha'
            rw [← ha']
            simpa [Alloc.setByte] using hext a ha)

private theorem storeLoop_byte?_write (h : Heap) (alloc : AllocId) (base v n k : Nat)
    (off : Nat) (hlo : base + k ≤ off) (hhi : off < base + n)
    (hlive : ∃ a, h.lookup alloc = some a)
    (hext : ∀ a, h.lookup alloc = some a → off < a.extent) :
    (Ptr.storeLoop h alloc base v n k).byte? alloc off = some (wordByte v (off - base)) :=
  storeLoop_byte?_write_aux (n - k) h alloc base v n k off rfl hlo hhi hlive hext

private theorem storeLoop_initialized_write_aux :
    (m : Nat) → ∀ (h : Heap) (alloc : AllocId) (base v n k : Nat) (off : Nat),
      n - k = m → base + k ≤ off → off < base + n →
      (∃ a, h.lookup alloc = some a) →
      (∀ a, h.lookup alloc = some a → off < a.extent) →
      (Ptr.storeLoop h alloc base v n k).initialized alloc off = true
  | 0, h, alloc, base, v, n, k, off, hm, hlo, hhi, hlive, hext => by
      have hle : n ≤ k := by omega
      omega
  | m + 1, h, alloc, base, v, n, k, off, hm, hlo, hhi, hlive, hext => by
      have hlt : k < n := by omega
      rw [Ptr.storeLoop.eq_def, if_pos hlt]
      by_cases hoff : off = base + k
      · subst hoff
        rw [storeLoop_initialized_frame (h := h.setByte alloc (base + k)
              (UInt8.ofNat (Nat.shiftRight v (8 * k)))) (alloc := alloc)
          (base := base) (v := v) (n := n) (k := k + 1) (id := alloc) (off := base + k)
          (by omega)]
        rcases hlive with ⟨a, ha⟩
        exact initialized_setByte_self h alloc (base + k)
          (UInt8.ofNat (Nat.shiftRight v (8 * k))) a ha (hext a ha)
      · have hoff' : base + (k + 1) ≤ off := by omega
        exact storeLoop_initialized_write_aux m
          (h.setByte alloc (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k))))
          alloc base v n (k + 1) off (by omega) hoff' hhi
          (by
            rcases hlive with ⟨a, ha⟩
            exact ⟨a.setByte (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k))),
              by
                rw [lookup_setByte_self h alloc (base + k)
                  (UInt8.ofNat (Nat.shiftRight v (8 * k))), ha]
                rfl⟩)
          (by
            intro a' ha'
            rcases hlive with ⟨a, ha⟩
            rw [lookup_setByte_self h alloc (base + k)
              (UInt8.ofNat (Nat.shiftRight v (8 * k))), ha] at ha'
            simp only [Option.map_some, Option.some.injEq] at ha'
            rw [← ha']
            simpa [Alloc.setByte] using hext a ha)

private theorem storeLoop_initialized_write (h : Heap) (alloc : AllocId) (base v n k : Nat)
    (off : Nat) (hlo : base + k ≤ off) (hhi : off < base + n)
    (hlive : ∃ a, h.lookup alloc = some a)
    (hext : ∀ a, h.lookup alloc = some a → off < a.extent) :
    (Ptr.storeLoop h alloc base v n k).initialized alloc off = true :=
  storeLoop_initialized_write_aux (n - k) h alloc base v n k off rfl hlo hhi hlive hext

private theorem bytes_of_byte?_some (h : Heap) (id : AllocId) (off : Nat) (b : UInt8)
    (hb : h.byte? id off = some b) :
    ∃ a, h.lookup id = some a ∧ a.bytes off = b := by
  unfold Heap.byte? at hb
  cases hl : h.lookup id with
  | none => simp [hl] at hb
  | some a =>
      simp only [hl, Option.bind_some] at hb
      split at hb
      · simp only [Option.some.injEq] at hb
        exact ⟨a, rfl, hb⟩
      · simp at hb

private theorem byte?_of_lookup (h : Heap) (id : AllocId) (a : Alloc)
    (ha : h.lookup id = some a) (off : Nat) (hb : off < a.extent) :
    h.byte? id off = some (a.bytes off) := by
  unfold Heap.byte?
  rw [ha]
  simp [Alloc.inBounds, hb]

private theorem initialized_of_lookup (h : Heap) (id : AllocId) (a : Alloc)
    (ha : h.lookup id = some a) (off : Nat) :
    h.initialized id off = a.readable off := by
  unfold Heap.initialized
  rw [ha]

private theorem read?_of_fault_none (p : PtrDesc) (h : Heap) (i : Nat) (a : Alloc)
    (ha : h.lookup p.alloc = some a) (hf : Ptr.readFault? p h i = none) :
    Ptr.read? p h i = .ok (Ptr.bytesNat a (p.offset + i * p.elem.bytes) p.elem.bytes) := by
  unfold Ptr.read?
  rw [hf]
  simp only [ha]

private theorem read?_fault_none_aux (p : PtrDesc) (h : Heap) (i : Nat) {w : Nat}
    (hr : Ptr.read? p h i = .ok w) : Ptr.readFault? p h i = none := by
  unfold Ptr.read? at hr
  cases hf : Ptr.readFault? p h i with
  | none => rfl
  | some f => simp [hf] at hr

private theorem writeFault?_none_extent (p : PtrDesc) (h : Heap) (i : Nat)
    (hwf : Ptr.writeFault? p h i = none) :
    ∃ a, h.lookup p.alloc = some a ∧
      p.offset + i * p.elem.bytes + p.elem.bytes ≤ a.extent := by
  unfold Ptr.writeFault? at hwf
  by_cases hc : p.isConst
  · rw [if_pos hc] at hwf
    simp at hwf
  · rw [if_neg hc] at hwf
    cases hl : h.lookup p.alloc with
    | none => simp [hl] at hwf
    | some a =>
        by_cases hb : p.offset + i * p.elem.bytes + p.elem.bytes ≤ a.extent
        · exact ⟨a, rfl, hb⟩
        · exfalso
          have hdec : decide (p.offset + i * p.elem.bytes + p.elem.bytes ≤ a.extent) = false := by
            rw [decide_eq_false_iff_not]
            exact hb
          simp [hl, hdec] at hwf

private theorem uninit?_congr (a a' : Alloc) (base n : Nat)
    (h : ∀ t, t < n → a'.readable (base + t) = a.readable (base + t)) :
    Ptr.uninit? a' base n = Ptr.uninit? a base n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [Ptr.uninit?]
      rw [h n (Nat.lt_succ_self n), ih (fun t ht => h t (Nat.lt_succ_of_lt ht))]

private theorem storeLoop_lookup_some_aux :
    (m : Nat) → ∀ (h : Heap) (alloc : AllocId) (base v n k : Nat) (id : AllocId) (a : Alloc),
      n - k = m → h.lookup id = some a →
      ∃ a', (Ptr.storeLoop h alloc base v n k).lookup id = some a' ∧ a'.extent = a.extent
  | 0, h, alloc, base, v, n, k, id, a, hm, ha => by
      have hle : n ≤ k := by omega
      rw [Ptr.storeLoop.eq_def, if_neg (by omega : ¬ k < n)]
      exact ⟨a, ha, rfl⟩
  | m + 1, h, alloc, base, v, n, k, id, a, hm, ha => by
      have hlt : k < n := by omega
      rw [Ptr.storeLoop.eq_def, if_pos hlt]
      by_cases hid : id = alloc
      · subst id
        have hstep : (h.setByte alloc (base + k)
            (UInt8.ofNat (Nat.shiftRight v (8 * k)))).lookup alloc =
            some (a.setByte (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k)))) := by
          rw [lookup_setByte_self h alloc (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k))), ha]
          rfl
        rcases storeLoop_lookup_some_aux m
          (h.setByte alloc (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k))))
          alloc base v n (k + 1) alloc
          (a.setByte (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k)))) (by omega) hstep
          with ⟨a', ha', hext⟩
        exact ⟨a', ha', by simpa [Alloc.setByte] using hext⟩
      · have hstep : (h.setByte alloc (base + k)
            (UInt8.ofNat (Nat.shiftRight v (8 * k)))).lookup id = some a := by
          rw [lookup_setByte_of_ne h hid (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k)))]
          exact ha
        exact storeLoop_lookup_some_aux m
          (h.setByte alloc (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k))))
          alloc base v n (k + 1) id a (by omega) hstep

private theorem storeLoop_lookup_some (h : Heap) (alloc : AllocId) (base v n k : Nat)
    (id : AllocId) (a : Alloc) (ha : h.lookup id = some a) :
    ∃ a', (Ptr.storeLoop h alloc base v n k).lookup id = some a' ∧ a'.extent = a.extent :=
  storeLoop_lookup_some_aux (n - k) h alloc base v n k id a rfl ha

private theorem storeLoop_lookup_none_aux :
    (m : Nat) → ∀ (h : Heap) (alloc : AllocId) (base v n k : Nat) (id : AllocId),
      n - k = m → h.lookup id = none →
      (Ptr.storeLoop h alloc base v n k).lookup id = none
  | 0, h, alloc, base, v, n, k, id, hm, ha => by
      have hle : n ≤ k := by omega
      rw [Ptr.storeLoop.eq_def, if_neg (by omega : ¬ k < n)]
      exact ha
  | m + 1, h, alloc, base, v, n, k, id, hm, ha => by
      have hlt : k < n := by omega
      rw [Ptr.storeLoop.eq_def, if_pos hlt]
      by_cases hid : id = alloc
      · subst id
        have hstep : (h.setByte alloc (base + k)
            (UInt8.ofNat (Nat.shiftRight v (8 * k)))).lookup alloc = none := by
          rw [lookup_setByte_self h alloc (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k))), ha]
          rfl
        exact storeLoop_lookup_none_aux m
          (h.setByte alloc (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k))))
          alloc base v n (k + 1) alloc (by omega) hstep
      · have hstep : (h.setByte alloc (base + k)
            (UInt8.ofNat (Nat.shiftRight v (8 * k)))).lookup id = none := by
          rw [lookup_setByte_of_ne h hid (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k)))]
          exact ha
        exact storeLoop_lookup_none_aux m
          (h.setByte alloc (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k))))
          alloc base v n (k + 1) id (by omega) hstep

private theorem storeLoop_lookup_none (h : Heap) (alloc : AllocId) (base v n k : Nat)
    (id : AllocId) (ha : h.lookup id = none) :
    (Ptr.storeLoop h alloc base v n k).lookup id = none :=
  storeLoop_lookup_none_aux (n - k) h alloc base v n k id rfl ha

private theorem storeLoop_lookup_frame_aux :
    (m : Nat) → ∀ (h : Heap) (alloc : AllocId) (base v n k : Nat) (id : AllocId),
      n - k = m → id ≠ alloc →
      (Ptr.storeLoop h alloc base v n k).lookup id = h.lookup id
  | 0, h, alloc, base, v, n, k, id, hm, hne => by
      have hle : n ≤ k := by omega
      rw [Ptr.storeLoop.eq_def, if_neg (by omega : ¬ k < n)]
  | m + 1, h, alloc, base, v, n, k, id, hm, hne => by
      have hlt : k < n := by omega
      rw [Ptr.storeLoop.eq_def, if_pos hlt]
      rw [storeLoop_lookup_frame_aux m
        (h.setByte alloc (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k))))
        alloc base v n (k + 1) id (by omega) hne]
      exact lookup_setByte_of_ne h hne (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k)))

private theorem storeLoop_lookup_frame (h : Heap) (alloc : AllocId) (base v n k : Nat)
    (id : AllocId) (hne : id ≠ alloc) :
    (Ptr.storeLoop h alloc base v n k).lookup id = h.lookup id :=
  storeLoop_lookup_frame_aux (n - k) h alloc base v n k id rfl hne

/-! ## Frame and size helpers -/

/-- The allocation size bound the witness geometry needs: `n` fits in whole
sixty-four-byte blocks. -/
private theorem nat_le_blockCount_mul_64 (n : Nat) : n ≤ blockCount n * 64 := by
  unfold blockCount
  omega

private theorem heapFrame_mono_aux {h h' : Heap} {ex ex' : AllocId → Nat → Prop}
    (hfr : HeapFrame h h' ex)
    (hsub : ∀ id off, ex id off → ex' id off) :
    HeapFrame h h' ex' := by
  refine ⟨?_, ?_⟩
  · intro id off hnot
    exact hfr.1 id off (fun hx => hnot (hsub id off hx))
  · intro id off hnot
    exact hfr.2 id off (fun hx => hnot (hsub id off hx))

private theorem heapFrame_of_iff {h h' : Heap} {ex ex' : AllocId → Nat → Prop}
    (hiff : ∀ id off, ex id off ↔ ex' id off) (hfr : HeapFrame h h' ex) :
    HeapFrame h h' ex' := by
  refine ⟨?_, ?_⟩
  · intro id off hnot
    exact hfr.1 id off (fun hx => hnot ((hiff id off).mp hx))
  · intro id off hnot
    exact hfr.2 id off (fun hx => hnot ((hiff id off).mp hx))

private theorem heapFrame_union_aux (p : PtrDesc) (h h' : Heap) (a b c : Nat)
    (hab : a ≤ b) (hbc : b ≤ c) :
    HeapFrame h h' (fun id off =>
      (id = p.alloc ∧ p.offset + a * p.elem.bytes ≤ off ∧
        off < p.offset + b * p.elem.bytes) ∨
      (id = p.alloc ∧ p.offset + b * p.elem.bytes ≤ off ∧
        off < p.offset + c * p.elem.bytes)) ↔
    HeapFrame h h' (fun id off => id = p.alloc ∧
      p.offset + a * p.elem.bytes ≤ off ∧ off < p.offset + c * p.elem.bytes) := by
  constructor
  · intro hfr
    have hle_ab : p.offset + a * p.elem.bytes ≤ p.offset + b * p.elem.bytes :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ hab) _
    have hle_bc : p.offset + b * p.elem.bytes ≤ p.offset + c * p.elem.bytes :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ hbc) _
    refine ⟨?_, ?_⟩
    · intro id off hnot
      apply hfr.1 id off
      intro hx
      apply hnot
      rcases hx with hx | hx
      · exact ⟨hx.1, hx.2.1, by omega⟩
      · exact ⟨hx.1, by omega, hx.2.2⟩
    · intro id off hnot
      apply hfr.2 id off
      intro hx
      apply hnot
      rcases hx with hx | hx
      · exact ⟨hx.1, hx.2.1, by omega⟩
      · exact ⟨hx.1, by omega, hx.2.2⟩
  · intro hfr
    refine ⟨?_, ?_⟩
    · intro id off hnot
      apply hfr.1 id off
      intro hx
      apply hnot
      by_cases hbnd : off < p.offset + b * p.elem.bytes
      · exact Or.inl ⟨hx.1, hx.2.1, hbnd⟩
      · exact Or.inr ⟨hx.1, by omega, hx.2.2⟩
    · intro id off hnot
      apply hfr.2 id off
      intro hx
      apply hnot
      by_cases hbnd : off < p.offset + b * p.elem.bytes
      · exact Or.inl ⟨hx.1, hx.2.1, hbnd⟩
      · exact Or.inr ⟨hx.1, by omega, hx.2.2⟩

/-- `BytesNat` splits at an index: the first `m` bytes are the low part. -/
theorem bytesNat_add (a : Alloc) (base m n : Nat) :
    Ptr.bytesNat a base (m + n) =
      Ptr.bytesNat a base m + 2 ^ (8 * m) * Ptr.bytesNat a (base + m) n := by
  induction n with
  | zero =>
      show Ptr.bytesNat a base m = Ptr.bytesNat a base m + 2 ^ (8 * m) * 0
      simp
  | succ n ih =>
      simp only [Nat.add_succ, Ptr.bytesNat]
      simp only [show Ptr.bytesNat a base (Nat.add m n) =
          Ptr.bytesNat a base m + 2 ^ (8 * m) * Ptr.bytesNat a (base + m) n from ih]
      simp only [Nat.shiftLeft_eq', Nat.shiftLeft_eq]
      have hb : a.bytes (base + Nat.add m n) = a.bytes (base + m + n) := by
        rw [Nat.add_assoc]
        rfl
      rw [hb]
      rw [Nat.mul_add]
      rw [show 2 ^ (8 * Nat.add m n) = 2 ^ (8 * m) * 2 ^ (8 * n) by
        simp [Nat.mul_add, Nat.pow_add]]
      ac_rfl

theorem bytesNat_of_wordByte_u32 (a : Alloc) (base v : Nat)
    (hb : ∀ j, j < 4 → a.bytes (base + j) = wordByte v j) :
    Ptr.bytesNat a base 4 = v % 2 ^ 32 := by
  simp only [Ptr.bytesNat, hb 0 (by decide), hb 1 (by decide), hb 2 (by decide),
    hb 3 (by decide)]
  simp only [wordByte, UInt8.toNat_ofNat', Nat.shiftLeft_eq', Nat.shiftLeft_eq,
    Nat.shiftRight_eq', Nat.shiftRight_eq_div_pow, Nat.reducePow]
  omega

theorem storeBytes_lookup_some (h : Heap) (p : PtrDesc) (i v : Nat)
    (id : AllocId) (a : Alloc) (ha : h.lookup id = some a) :
    ∃ a', (storeBytes h p i v).lookup id = some a' ∧ a'.extent = a.extent := by
  simpa [storeBytes] using storeLoop_lookup_some h p.alloc (p.offset + i * p.elem.bytes)
    v p.elem.bytes 0 id a ha

theorem storeBytes_lookup_none (h : Heap) (p : PtrDesc) (i v : Nat)
    (id : AllocId) (ha : h.lookup id = none) :
    (storeBytes h p i v).lookup id = none := by
  simpa [storeBytes] using storeLoop_lookup_none h p.alloc (p.offset + i * p.elem.bytes)
    v p.elem.bytes 0 id ha

theorem storeBytes_lookup_frame (h : Heap) (p q : PtrDesc) (i v : Nat)
    (hne : p.alloc ≠ q.alloc) :
    (storeBytes h q i v).lookup p.alloc = h.lookup p.alloc := by
  simpa [storeBytes] using
    storeLoop_lookup_frame h q.alloc (q.offset + i * q.elem.bytes) v q.elem.bytes 0
      p.alloc hne

theorem storeBytes_byte?_self_u32 (h : Heap) (p : PtrDesc) (i v : Nat)
    (hp : p.elem = .u32) (j : Nat) (hj : j < 4)
    (hlive : ∃ a, h.lookup p.alloc = some a)
    (hext : ∀ a, h.lookup p.alloc = some a →
      p.offset + i * p.elem.bytes + j < a.extent) :
    (storeBytes h p i v).byte? p.alloc (p.offset + i * p.elem.bytes + j) =
      some (wordByte v j) := by
  have hjb : j < p.elem.bytes := by rw [hp]; exact hj
  have h := storeLoop_byte?_write h p.alloc (p.offset + i * p.elem.bytes) v
    p.elem.bytes 0 (p.offset + i * p.elem.bytes + j)
    (by omega) (by omega) hlive hext
  simpa [storeBytes, Nat.add_sub_cancel_left] using h

theorem storeBytes_initialized_self_u32 (h : Heap) (p : PtrDesc) (i v : Nat)
    (hp : p.elem = .u32) (j : Nat) (hj : j < 4)
    (hlive : ∃ a, h.lookup p.alloc = some a)
    (hext : ∀ a, h.lookup p.alloc = some a →
      p.offset + i * p.elem.bytes + j < a.extent) :
    (storeBytes h p i v).initialized p.alloc
      (p.offset + i * p.elem.bytes + j) = true := by
  have hjb : j < p.elem.bytes := by rw [hp]; exact hj
  have h := storeLoop_initialized_write h p.alloc (p.offset + i * p.elem.bytes) v
    p.elem.bytes 0 (p.offset + i * p.elem.bytes + j)
    (by omega) (by omega) hlive hext
  simpa [storeBytes] using h

theorem storeBytes_byte?_frame (h : Heap) (p : PtrDesc) (i v : Nat)
    {id : AllocId} {off : Nat} (hnot : ¬ InElem p i id off) :
    (storeBytes h p i v).byte? id off = h.byte? id off := by
  simpa [storeBytes] using
    storeLoop_byte?_frame h p.alloc (p.offset + i * p.elem.bytes) v p.elem.bytes 0 id off hnot

theorem storeBytes_initialized_frame (h : Heap) (p : PtrDesc) (i v : Nat)
    {id : AllocId} {off : Nat} (hnot : ¬ InElem p i id off) :
    (storeBytes h p i v).initialized id off = h.initialized id off := by
  simpa [storeBytes] using
    storeLoop_initialized_frame h p.alloc (p.offset + i * p.elem.bytes) v p.elem.bytes 0 id off hnot

theorem readFault?_eq_none_iff (p : PtrDesc) (h : Heap) (i : Nat) (a : Alloc)
    (hl : h.lookup p.alloc = some a) :
    (Ptr.readFault? p h i = none) ↔
      (p.offset + i * p.elem.bytes + p.elem.bytes ≤ a.extent ∧
       ∀ j, j < p.elem.bytes → a.readable (p.offset + i * p.elem.bytes + j) = true) := by
  unfold Ptr.readFault?
  rw [hl]
  by_cases hb : p.offset + i * p.elem.bytes + p.elem.bytes ≤ a.extent
  · simp only [decide_eq_true_eq, hb, ite_true]
    rw [uninit?_eq_none_iff]
    simp [hb]
  · simp [decide_eq_true_eq, hb]

/-- A successful read is exactly the little-endian bytes. -/
theorem read?_value (p : PtrDesc) (h : Heap) (i : Nat) {w : Nat}
    (hr : Ptr.read? p h i = .ok w) (a : Alloc) (ha : h.lookup p.alloc = some a) :
    w = Ptr.bytesNat a (p.offset + i * p.elem.bytes) p.elem.bytes := by
  have hf := read?_fault_none_aux p h i hr
  have h := read?_of_fault_none p h i a ha hf
  rw [h] at hr
  injection hr with hw
  exact hw.symm

/-- Success implies the checked-read predicate. -/
theorem read?_fault_none (p : PtrDesc) (h : Heap) (i : Nat) {w : Nat}
    (hr : Ptr.read? p h i = .ok w) : Ptr.readFault? p h i = none :=
  read?_fault_none_aux p h i hr

theorem read?_storeBytes_self_u32 (h : Heap) (p : PtrDesc) (i v : Nat)
    (hp : p.elem = .u32) (hv : v < 2 ^ 32)
    (hwf : Ptr.writeFault? p h i = none) :
    Ptr.read? p (storeBytes h p i v) i = .ok v := by
  have hp4 : p.elem.bytes = 4 := by rw [hp]; rfl
  rcases writeFault?_none_extent p h i hwf with ⟨a, ha, hbound⟩
  rcases storeBytes_lookup_some h p i v p.alloc a ha with ⟨a', ha', hext⟩
  have hbound4 : p.offset + i * p.elem.bytes + p.elem.bytes ≤ a'.extent := by
    rw [hext]; exact hbound
  have hbyte : ∀ t, t < 4 → a'.bytes (p.offset + i * p.elem.bytes + t) = wordByte v t := by
    intro t ht
    have hext0 : ∀ a0, h.lookup p.alloc = some a0 →
        p.offset + i * p.elem.bytes + t < a0.extent := by
      intro a0 ha0
      rw [ha] at ha0
      have heq : a0 = a := by simpa using ha0.symm
      rw [heq]
      rw [hp4] at hbound ⊢
      omega
    have hbit : (storeBytes h p i v).byte? p.alloc
        (p.offset + i * p.elem.bytes + t) = some (wordByte v t) :=
      storeBytes_byte?_self_u32 h p i v hp t ht ⟨a, ha⟩ hext0
    rcases bytes_of_byte?_some (storeBytes h p i v) p.alloc
      (p.offset + i * p.elem.bytes + t) (wordByte v t) hbit with ⟨a3, ha3, hb3⟩
    rw [ha'] at ha3
    have heq : a3 = a' := by simpa using ha3.symm
    rw [heq] at hb3
    exact hb3
  have hinit : ∀ t, t < 4 → a'.readable (p.offset + i * p.elem.bytes + t) = true := by
    intro t ht
    have hext0 : ∀ a0, h.lookup p.alloc = some a0 →
        p.offset + i * p.elem.bytes + t < a0.extent := by
      intro a0 ha0
      rw [ha] at ha0
      have heq : a0 = a := by simpa using ha0.symm
      rw [heq]
      rw [hp4] at hbound ⊢
      omega
    have hbit := storeBytes_initialized_self_u32 h p i v hp t ht ⟨a, ha⟩ hext0
    rw [initialized_of_lookup (storeBytes h p i v) p.alloc a' ha'
      (p.offset + i * p.elem.bytes + t)] at hbit
    exact hbit
  have hf : Ptr.readFault? p (storeBytes h p i v) i = none := by
    rw [readFault?_eq_none_iff p (storeBytes h p i v) i a' ha']
    refine ⟨hbound4, ?_⟩
    intro t ht
    rw [hp4] at ht
    exact hinit t ht
  have hval : Ptr.bytesNat a' (p.offset + i * p.elem.bytes) p.elem.bytes = v := by
    have h := bytesNat_of_wordByte_u32 a' (p.offset + i * p.elem.bytes) v hbyte
    rw [hp4] at h ⊢
    rw [h, Nat.mod_eq_of_lt hv]
  rw [read?_of_fault_none p (storeBytes h p i v) i a' ha' hf, hval]

theorem readFault?_storeBytes_ne_u32 (h : Heap) (p : PtrDesc) (i j : Nat) (v : Nat)
    (hp : p.elem = .u32) (hij : j ≠ i) :
    Ptr.readFault? p (storeBytes h p i v) j = Ptr.readFault? p h j := by
  have hp4 : p.elem.bytes = 4 := by rw [hp]; rfl
  cases hl : h.lookup p.alloc with
  | none =>
      have hH : (storeBytes h p i v).lookup p.alloc = none :=
        storeBytes_lookup_none h p i v p.alloc hl
      simp only [Ptr.readFault?, hH, hl]
  | some a =>
      rcases storeBytes_lookup_some h p i v p.alloc a hl with ⟨a', ha', hext⟩
      simp only [Ptr.readFault?, ha', hl, hext]
      by_cases hc : decide (p.offset + j * p.elem.bytes + p.elem.bytes ≤ a.extent) = true
      · simp only [hc]
        apply uninit?_congr
        intro t ht
        rw [hp4] at ht
        have hnot : ¬ InElem p i p.alloc (p.offset + j * p.elem.bytes + t) := by
          intro hw
          simp only [InElem] at hw
          rw [hp4] at hw
          omega
        rw [← initialized_of_lookup (storeBytes h p i v) p.alloc a' ha'
              (p.offset + j * p.elem.bytes + t),
            storeBytes_initialized_frame h p i v hnot,
            initialized_of_lookup h p.alloc a hl (p.offset + j * p.elem.bytes + t)]
      · simp [hc]

theorem read?_storeBytes_ne_u32 (h : Heap) (p : PtrDesc) (i j : Nat) (v : Nat)
    (hp : p.elem = .u32) (hij : j ≠ i) :
    Ptr.read? p (storeBytes h p i v) j = Ptr.read? p h j := by
  have hp4 : p.elem.bytes = 4 := by rw [hp]; rfl
  have hf := readFault?_storeBytes_ne_u32 h p i j v hp hij
  cases hl : h.lookup p.alloc with
  | none =>
      have hH : (storeBytes h p i v).lookup p.alloc = none :=
        storeBytes_lookup_none h p i v p.alloc hl
      simp only [Ptr.read?, Ptr.readFault?, hl, hH]
  | some a =>
      rcases storeBytes_lookup_some h p i v p.alloc a hl with ⟨a', ha', hext⟩
      by_cases hfj : Ptr.readFault? p h j = none
      · have hfs : Ptr.readFault? p (storeBytes h p i v) j = none := by
          rw [hf]; exact hfj
        rw [read?_of_fault_none p (storeBytes h p i v) j a' ha' hfs,
            read?_of_fault_none p h j a hl hfj]
        have hbytes : Ptr.bytesNat a' (p.offset + j * p.elem.bytes) p.elem.bytes =
            Ptr.bytesNat a (p.offset + j * p.elem.bytes) p.elem.bytes := by
          apply bytesNat_congr
          intro t ht
          rcases (readFault?_eq_none_iff p h j a hl).mp hfj with ⟨hb, _⟩
          have hlt : p.offset + j * p.elem.bytes + t < a.extent := by
            rw [hp4] at hb ht ⊢
            omega
          have hlt' : p.offset + j * p.elem.bytes + t < a'.extent := by rw [hext]; exact hlt
          have hnot : ¬ InElem p i p.alloc (p.offset + j * p.elem.bytes + t) := by
            intro hw
            simp only [InElem] at hw
            rw [hp4] at hw
            omega
          have hb1 : h.byte? p.alloc (p.offset + j * p.elem.bytes + t) =
              some (a.bytes (p.offset + j * p.elem.bytes + t)) :=
            byte?_of_lookup h p.alloc a hl _ hlt
          have hb2 : (storeBytes h p i v).byte? p.alloc (p.offset + j * p.elem.bytes + t) =
              some (a'.bytes (p.offset + j * p.elem.bytes + t)) :=
            byte?_of_lookup (storeBytes h p i v) p.alloc a' ha' _ hlt'
          have hs : some (a'.bytes (p.offset + j * p.elem.bytes + t)) =
              some (a.bytes (p.offset + j * p.elem.bytes + t)) := by
            rw [← hb2, storeBytes_byte?_frame h p i v hnot, hb1]
          exact Option.some.inj hs
        rw [hbytes]
      · cases hfj' : Ptr.readFault? p h j with
        | none => exact absurd hfj' hfj
        | some f =>
            have hfs : Ptr.readFault? p (storeBytes h p i v) j = some f := by
              rw [hf, hfj']
            simp only [Ptr.read?, hfj', hfs]

theorem writeFault?_storeBytes (h : Heap) (p q : PtrDesc) (i j v : Nat) :
    Ptr.writeFault? p (storeBytes h q i v) j = Ptr.writeFault? p h j := by
  by_cases hc : p.isConst = false
  · cases hl : h.lookup p.alloc with
    | none =>
        have hH : (storeBytes h q i v).lookup p.alloc = none :=
          storeBytes_lookup_none h q i v p.alloc hl
        simp [Ptr.writeFault?, hc, hl, hH]
    | some a =>
        rcases storeBytes_lookup_some h q i v p.alloc a hl with ⟨a', ha', hext⟩
        simp [Ptr.writeFault?, hc, hl, ha', hext]
  · have hct : p.isConst = true := by simpa using hc
    simp [Ptr.writeFault?, hct]

theorem heapFrame_trans {h₁ h₂ h₃ : Heap} {ex₁ ex₂ : AllocId → Nat → Prop}
    (h₁₂ : HeapFrame h₁ h₂ ex₁) (h₂₃ : HeapFrame h₂ h₃ ex₂) :
    HeapFrame h₁ h₃ (fun id off => ex₁ id off ∨ ex₂ id off) := by
  refine ⟨?_, ?_⟩
  · intro id off hnot
    exact (h₂₃.1 id off (fun hx => hnot (Or.inr hx))).trans
      (h₁₂.1 id off (fun hx => hnot (Or.inl hx)))
  · intro id off hnot
    exact (h₂₃.2 id off (fun hx => hnot (Or.inr hx))).trans
      (h₁₂.2 id off (fun hx => hnot (Or.inl hx)))

/-- A heap frame whose excluded bytes miss the element at `j` leaves the read at
`j` unchanged. -/
private theorem read?_eq_of_heapFrame {h h' : Heap} {p : PtrDesc} {a a' : Alloc}
    {ex : AllocId → Nat → Prop} (hfr : HeapFrame h h' ex)
    (ha : h.lookup p.alloc = some a) (ha' : h'.lookup p.alloc = some a')
    (hext : a'.extent = a.extent) {j : Nat}
    (hdisj : ∀ t, t < p.elem.bytes → ¬ ex p.alloc (p.offset + j * p.elem.bytes + t)) :
    Ptr.read? p h' j = Ptr.read? p h j := by
  have hfault : Ptr.readFault? p h' j = Ptr.readFault? p h j := by
    unfold Ptr.readFault?
    rw [ha', ha]
    by_cases hb : p.offset + j * p.elem.bytes + p.elem.bytes ≤ a.extent
    · have hb' : p.offset + j * p.elem.bytes + p.elem.bytes ≤ a'.extent := by
        rw [hext]; exact hb
      simp only [decide_eq_true_eq, hb, hb', ite_true]
      apply uninit?_congr
      intro t ht
      have hinit := hfr.2 p.alloc (p.offset + j * p.elem.bytes + t) (hdisj t ht)
      rw [initialized_of_lookup h' p.alloc a' ha',
          initialized_of_lookup h p.alloc a ha] at hinit
      exact hinit
    · have hb' : ¬ (p.offset + j * p.elem.bytes + p.elem.bytes ≤ a'.extent) := by
        rw [hext]; exact hb
      simp only [decide_eq_true_eq, hb, hb', ite_false]
  cases hf : Ptr.readFault? p h j with
  | some f => simp [Ptr.read?, hfault, hf]
  | none =>
      rw [read?_of_fault_none p h' j a' ha' (by rw [hfault]; exact hf),
          read?_of_fault_none p h j a ha hf]
      have hbytes : Ptr.bytesNat a' (p.offset + j * p.elem.bytes) p.elem.bytes =
          Ptr.bytesNat a (p.offset + j * p.elem.bytes) p.elem.bytes := by
        apply bytesNat_congr
        intro t ht
        rcases (readFault?_eq_none_iff p h j a ha).mp hf with ⟨hb, _⟩
        have hlt : p.offset + j * p.elem.bytes + t < a.extent := by omega
        have hlt' : p.offset + j * p.elem.bytes + t < a'.extent := by rw [hext]; exact hlt
        have hb1 : h.byte? p.alloc (p.offset + j * p.elem.bytes + t) =
            some (a.bytes (p.offset + j * p.elem.bytes + t)) :=
          byte?_of_lookup h p.alloc a ha _ hlt
        have hb2 : h'.byte? p.alloc (p.offset + j * p.elem.bytes + t) =
            some (a'.bytes (p.offset + j * p.elem.bytes + t)) :=
          byte?_of_lookup h' p.alloc a' ha' _ hlt'
        have hs : some (a'.bytes (p.offset + j * p.elem.bytes + t)) =
            some (a.bytes (p.offset + j * p.elem.bytes + t)) := by
          rw [← hb2, hfr.1 p.alloc (p.offset + j * p.elem.bytes + t) (hdisj t ht), hb1]
        exact Option.some.inj hs
      rw [hbytes]


/-- A `u32` store loop leaves earlier reads unchanged: every element it writes
is below `i`, so the read at `i` is untouched. -/
private theorem writeEntries_below (p : PtrDesc) (hp : p.elem = .u32) (h : Heap)
    (i : Nat) (xs : List Nat) {h' : Heap}
    (hrun : writeEntries p h i xs = .ok h') :
    ∀ j, j < i → Ptr.read? p h' j = Ptr.read? p h j := by
  induction xs generalizing i h h' with
  | nil =>
      simp only [writeEntries] at hrun
      cases hrun
      intro j hj
      rfl
  | cons v vs ih =>
      cases hf : Ptr.writeFault? p h i with
      | some f =>
          have hwerr : Ptr.write? p h i v = .error f := by
            unfold Ptr.write?
            rw [hf]
          simp only [writeEntries, hwerr] at hrun
          cases hrun
      | none =>
          have hw : Ptr.write? p h i v = .ok (storeBytes h p i v) := by
            unfold Ptr.write? storeBytes
            rw [hf]
          have hstep : writeEntries p h i (v :: vs) =
              writeEntries p (storeBytes h p i v) (i + 1) vs := by
            simp only [writeEntries, hw]
          rw [hstep] at hrun
          intro j hj
          rw [ih (storeBytes h p i v) (i + 1) hrun j (by omega)]
          exact read?_storeBytes_ne_u32 h p i j v hp (by omega)

theorem writeEntries_spec (p : PtrDesc) (h : Heap) (i : Nat) (xs : List Nat)
    (hp : p.elem = .u32)
    (hf : ∀ k, k < xs.length → Ptr.writeFault? p h (i + k) = none)
    (hv : ∀ k, k < xs.length → xs.getD k 0 < 2 ^ 32) :
    ∃ h' : Heap, writeEntries p h i xs = .ok h' ∧ WordsRun p h h' i xs := by
  induction xs generalizing i h with
  | nil =>
      refine ⟨h, ?_, ?_⟩
      · simp only [writeEntries]
      · refine ⟨?_, ?_, ?_, ?_⟩
        · intro k hk
          exact absurd hk (Nat.not_lt_zero k)
        · intro a ha
          exact ⟨a, ha, rfl⟩
        · intro j
          rfl
        · refine ⟨?_, ?_⟩ <;> intro id off hnot <;> rfl
  | cons v vs ih =>
      have hk0 : Ptr.writeFault? p h i = none := by
        have := hf 0 (by simp)
        simpa using this
      have hv0 : v < 2 ^ 32 := by
        have := hv 0 (by simp)
        simpa using this
      have hw : Ptr.write? p h i v = .ok (storeBytes h p i v) := by
        unfold Ptr.write? storeBytes
        rw [hk0]
      have hstep : writeEntries p h i (v :: vs) =
          writeEntries p (storeBytes h p i v) (i + 1) vs := by
        simp only [writeEntries, hw]
      have hf' : ∀ k, k < vs.length →
          Ptr.writeFault? p (storeBytes h p i v) (i + 1 + k) = none := by
        intro k hk
        rw [writeFault?_storeBytes]
        have hk' : k + 1 < (v :: vs).length := by
          simp only [List.length_cons]
          omega
        have := hf (k + 1) hk'
        have hidx : i + (k + 1) = i + 1 + k := by omega
        rw [hidx] at this
        exact this
      have hv' : ∀ k, k < vs.length → vs.getD k 0 < 2 ^ 32 := by
        intro k hk
        have := hv (k + 1) (by simp only [List.length_cons]; omega)
        simpa using this
      obtain ⟨h', hrun, hwords⟩ := ih (storeBytes h p i v) (i + 1) hf' hv'
      refine ⟨h', ?_, ?_⟩
      · rw [hstep]
        exact hrun
      · have hstepFrame : HeapFrame h (storeBytes h p i v) (fun id off => id = p.alloc ∧
            p.offset + i * p.elem.bytes ≤ off ∧
            off < p.offset + (i + 1) * p.elem.bytes) := by
          refine heapFrame_mono_aux
            (hfr := ⟨fun id off hnot => storeBytes_byte?_frame h p i v hnot,
              fun id off hnot => storeBytes_initialized_frame h p i v hnot⟩) ?_
          intro id off hmem
          simp only [InElem] at hmem
          refine ⟨hmem.1, hmem.2.1, ?_⟩
          rw [Nat.succ_mul]
          omega
        have htrans := heapFrame_trans hstepFrame hwords.frame
        have hunion := (heapFrame_union_aux p h h' i (i + 1) (i + 1 + vs.length)
          (by omega) (by omega)).mp htrans
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro k hk
          cases k with
          | zero =>
              have hbelow := writeEntries_below p hp (storeBytes h p i v) (i + 1) vs hrun i (by omega)
              simp only [Nat.add_zero, List.getD_cons_zero]
              rw [hbelow]
              exact read?_storeBytes_self_u32 h p i v hp hv0 hk0
          | succ k' =>
              have hk' : k' < vs.length := by simpa using hk
              have hidx : i + (k' + 1) = i + 1 + k' := by omega
              rw [hidx]
              simpa using hwords.reads k' hk'
        · intro a ha
          rcases storeBytes_lookup_some h p i v p.alloc a ha with ⟨a0, ha0, he0⟩
          rcases hwords.liveExtent a0 ha0 with ⟨a1, ha1, he1⟩
          exact ⟨a1, ha1, he1.trans he0⟩
        · intro j
          rw [hwords.writeFault_eq, writeFault?_storeBytes]
        · have hidx : i + (v :: vs).length = i + 1 + vs.length := by
            simp only [List.length_cons]
            omega
          refine heapFrame_mono_aux (hfr := hunion) ?_
          intro id off hmem
          refine ⟨hmem.1, hmem.2.1, ?_⟩
          rw [hidx]
          exact hmem.2.2

theorem writeSentinels_spec (p : PtrDesc) (h : Heap) (start n j : Nat)
    (hp : p.elem = .u32) (hn : n < 2 ^ 32)
    (hf : ∀ t, t < j → Ptr.writeFault? p h (start + t) = none) :
    ∃ h' : Heap, writeSentinels p h start n j = .ok h' ∧
      (∀ k, start ≤ k → k < start + j → Ptr.read? p h' k = .ok n) ∧
      (∀ k, k < start → Ptr.read? p h' k = Ptr.read? p h k) ∧
      (∀ a : Alloc, h.lookup p.alloc = some a →
        ∃ a' : Alloc, h'.lookup p.alloc = some a' ∧ a'.extent = a.extent) ∧
      (∀ t, Ptr.writeFault? p h' t = Ptr.writeFault? p h t) ∧
      HeapFrame h h' (fun id off => id = p.alloc ∧
        p.offset + start * p.elem.bytes ≤ off ∧
        off < p.offset + (start + j) * p.elem.bytes) := by
  induction j generalizing h with
  | zero =>
      refine ⟨h, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [writeSentinels]
      · intro k hk1 hk2
        exfalso
        omega
      · intro k hk
        rfl
      · intro a ha
        exact ⟨a, ha, rfl⟩
      · intro t
        rfl
      · refine ⟨?_, ?_⟩ <;> intro id off hnot <;> rfl
  | succ j ih =>
      have hk : Ptr.writeFault? p h (start + j) = none := hf j (by omega)
      have hw : Ptr.write? p h (start + j) n = .ok (storeBytes h p (start + j) n) := by
        unfold Ptr.write? storeBytes
        rw [hk]
      have hstep : writeSentinels p h start n (j + 1) =
          writeSentinels p (storeBytes h p (start + j) n) start n j := by
        simp only [writeSentinels, hw]
      have hf' : ∀ t, t < j →
          Ptr.writeFault? p (storeBytes h p (start + j) n) (start + t) = none := by
        intro t ht
        rw [writeFault?_storeBytes]
        exact hf t (by omega)
      obtain ⟨h', hrun, hreads, hbelow, hlive, hwf, hframe⟩ :=
        ih (storeBytes h p (start + j) n) hf'
      have hstepFrame : HeapFrame h (storeBytes h p (start + j) n) (fun id off =>
          id = p.alloc ∧ p.offset + (start + j) * p.elem.bytes ≤ off ∧
            off < p.offset + (start + j + 1) * p.elem.bytes) := by
        refine heapFrame_mono_aux
          (hfr := ⟨fun id off hnot => storeBytes_byte?_frame h p (start + j) n hnot,
            fun id off hnot => storeBytes_initialized_frame h p (start + j) n hnot⟩) ?_
        intro id off hmem
        simp only [InElem] at hmem
        refine ⟨hmem.1, hmem.2.1, ?_⟩
        rw [Nat.succ_mul]
        omega
      refine ⟨h', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hstep]
        exact hrun
      · intro k hk1 hk2
        by_cases hkj : k < start + j
        · exact hreads k hk1 hkj
        · have hk_eq : k = start + j := by omega
          subst hk_eq
          rcases writeFault?_none_extent p h (start + j) hk with ⟨a, ha, _⟩
          rcases storeBytes_lookup_some h p (start + j) n p.alloc a ha with ⟨a0, ha0, he0⟩
          rcases hlive a0 ha0 with ⟨a', ha', he1⟩
          have hext' : a'.extent = a.extent := he1.trans he0
          have hread0 : Ptr.read? p (storeBytes h p (start + j) n) (start + j) = .ok n :=
            read?_storeBytes_self_u32 h p (start + j) n hp hn hk
          have hread' : Ptr.read? p h' (start + j) =
              Ptr.read? p (storeBytes h p (start + j) n) (start + j) := by
            apply read?_eq_of_heapFrame (hfr := hframe) (ha := ha0) (ha' := ha')
              (hext := he1)
            intro t ht hmem
            exact absurd hmem.2.2 (by omega)
          rw [hread', hread0]
      · intro k hklt
        rw [hbelow k hklt]
        exact read?_storeBytes_ne_u32 h p (start + j) k n hp (by omega)
      · intro a ha
        rcases storeBytes_lookup_some h p (start + j) n p.alloc a ha with ⟨a0, ha0, he0⟩
        rcases hlive a0 ha0 with ⟨a1, ha1, he1⟩
        exact ⟨a1, ha1, he1.trans he0⟩
      · intro t
        rw [hwf t, writeFault?_storeBytes]
      · have htrans := heapFrame_trans hstepFrame hframe
        have hordered := heapFrame_of_iff
          (ex := fun id off =>
            ((id = p.alloc ∧ p.offset + (start + j) * p.elem.bytes ≤ off ∧
              off < p.offset + (start + j + 1) * p.elem.bytes) ∨
             (id = p.alloc ∧ p.offset + start * p.elem.bytes ≤ off ∧
              off < p.offset + (start + j) * p.elem.bytes)))
          (ex' := fun id off =>
            ((id = p.alloc ∧ p.offset + start * p.elem.bytes ≤ off ∧
              off < p.offset + (start + j) * p.elem.bytes) ∨
             (id = p.alloc ∧ p.offset + (start + j) * p.elem.bytes ≤ off ∧
              off < p.offset + (start + j + 1) * p.elem.bytes)))
          (by intro id off; exact Or.comm) htrans
        exact (heapFrame_union_aux p h h' start (start + j) (start + j + 1)
          (by omega) (by omega)).mp hordered

theorem epAddr_u32 (p : PtrDesc) (hp : p.elem = .u32) (k : Nat) :
    p.offset + k * p.elem.bytes = p.offset + 4 * k := by
  rw [hp]
  rw [show Ty.bytes .u32 = 4 from rfl]
  rw [Nat.mul_comm k 4]

theorem valuesLt_two_pow {xs : List Nat} {n : Nat}
    (hn : n < 2 ^ 30)
    (hv : ∀ k, k < xs.length → xs.getD k 0 < n) :
    ∀ k, k < xs.length → xs.getD k 0 < 2 ^ 32 := by
  intro k hk
  have := hv k hk
  omega

theorem entriesRep_readFault {h : Heap} {p : PtrDesc} {cap n : Nat} {xs : List Nat}
    (hrep : EntriesRep h p cap n xs) {k : Nat} (hk : k < xs.length + 8) :
    Ptr.readFault? p h k = none := by
  by_cases hkl : k < xs.length
  · exact read?_fault_none_aux p h k (hrep.«prefix» k hkl)
  · exact read?_fault_none_aux p h k (hrep.sentinel k (by omega) hk)

theorem entriesRep_checkedPtrRead {h : Heap} {p : PtrDesc} {cap n : Nat} {xs : List Nat}
    (hrep : EntriesRep h p cap n xs) {k : Nat} (hk : k < xs.length + 8) :
    CheckedPtrRead p h k :=
  entriesRep_readFault hrep hk

private theorem epWitnessHeap_lookup (n : Nat) (xs : List Nat) :
    (epWitnessHeap n xs).lookup 0 = some (epWitnessAlloc n xs) := by
  simp [epWitnessHeap, Heap.lookup, Heap.setAlloc, Heap.empty]

private theorem epPreHeap_lookup (n : Nat) :
    (epPreHeap n).lookup 0 = some (epPreAlloc n) := by
  simp [epPreHeap, Heap.lookup, Heap.setAlloc, Heap.empty]

private theorem epWitnessSlot_lt {xs : List Nat} {n : Nat} (hn : n < 2 ^ 30)
    (hvals : ∀ k, k < xs.length → xs.getD k 0 < n) (k : Nat) :
    epWitnessSlot xs n k < 2 ^ 32 := by
  by_cases hk : k < xs.length
  · rw [epWitnessSlot, if_pos hk]
    have := hvals k hk
    omega
  · rw [epWitnessSlot, if_neg hk]
    omega

private theorem epWitness_read (n : Nat) (xs : List Nat) (hn : n < 2 ^ 30)
    (hvals : ∀ k, k < xs.length → xs.getD k 0 < n)
    {m : Nat} (hm : m < blockCount n * 64 + 8) :
    Ptr.read? (epWitnessPtr n) (epWitnessHeap n xs) m = .ok (epWitnessSlot xs n m) := by
  have ha : (epWitnessHeap n xs).lookup (epWitnessPtr n).alloc = some (epWitnessAlloc n xs) := by
    simpa [epWitnessPtr] using epWitnessHeap_lookup n xs
  have hfault : Ptr.readFault? (epWitnessPtr n) (epWitnessHeap n xs) m = none := by
    rw [readFault?_eq_none_iff (epWitnessPtr n) (epWitnessHeap n xs) m
      (epWitnessAlloc n xs) ha]
    constructor
    · simp only [epWitnessPtr, epWitnessAlloc, Ty.bytes_u32]
      omega
    · intro j hj
      have hj4 : j < 4 := by simpa [epWitnessPtr, Ty.bytes_u32] using hj
      have hlt : 0 + m * 4 + j < 4 * (blockCount n * 64 + 8) := by omega
      simp only [epWitnessPtr, Ty.bytes_u32, Alloc.readable, Alloc.inBounds,
        epWitnessAlloc, decide_eq_true_eq, hlt, Bool.and_self]
  have hslot : epWitnessSlot xs n m < 2 ^ 32 := epWitnessSlot_lt hn hvals m
  have hval : Ptr.bytesNat (epWitnessAlloc n xs)
      ((epWitnessPtr n).offset + m * (epWitnessPtr n).elem.bytes)
      (epWitnessPtr n).elem.bytes = epWitnessSlot xs n m := by
    have hb : ∀ j, j < 4 → (epWitnessAlloc n xs).bytes
        ((epWitnessPtr n).offset + m * (epWitnessPtr n).elem.bytes + j) =
          wordByte (epWitnessSlot xs n m) j := by
      intro j hj
      simp only [epWitnessPtr, Ty.bytes_u32, epWitnessAlloc]
      have hd : (0 + m * 4 + j) / 4 = m := by omega
      have hmod : (0 + m * 4 + j) % 4 = j := by omega
      rw [hd, hmod]
    have h := bytesNat_of_wordByte_u32 (epWitnessAlloc n xs)
      ((epWitnessPtr n).offset + m * (epWitnessPtr n).elem.bytes) (epWitnessSlot xs n m) hb
    simpa only [epWitnessPtr, Ty.bytes_u32] using h.trans (Nat.mod_eq_of_lt hslot)
  rw [read?_of_fault_none (epWitnessPtr n) (epWitnessHeap n xs) m (epWitnessAlloc n xs)
    ha hfault, hval]

private theorem epWitness_writeFault (n : Nat) (xs : List Nat) {k : Nat}
    (hk : k < blockCount n * 64 + 8) :
    Ptr.writeFault? (epWitnessPtr n) (epWitnessHeap n xs) k = none := by
  have hb : 0 + k * 4 + 4 ≤ 4 * (blockCount n * 64 + 8) := by omega
  simp only [Ptr.writeFault?, epWitnessPtr, Ty.bytes_u32, Bool.false_eq_true, if_false,
    epWitnessHeap, Heap.lookup, Heap.setAlloc, Heap.empty, epWitnessAlloc,
    decide_eq_true_eq, hb, ite_true]

theorem witnessHeap_entriesRep (n : Nat) (xs : List Nat)
    (hcount : xs.length ≤ n)
    (hvals : ∀ k, k < xs.length → xs.getD k 0 < n)
    (hn : n < 2 ^ 30) :
    EntriesRep (epWitnessHeap n xs) (epWitnessPtr n)
      (blockCount n * 64 + 8) n xs := by
  have hcapfit : xs.length + 8 ≤ blockCount n * 64 + 8 := by
    have := nat_le_blockCount_mul_64 n
    omega
  have hgeom : EntriesGeom (epWitnessHeap n xs) (epWitnessPtr n)
      (blockCount n * 64 + 8) n xs := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl, hcapfit, hcount, hvals, by omega⟩
    · exact ⟨epWitnessAlloc n xs, by simpa [epWitnessPtr] using epWitnessHeap_lookup n xs⟩
    · intro a ha
      have ha' : (epWitnessHeap n xs).lookup 0 = some a := by simpa [epWitnessPtr] using ha
      rw [epWitnessHeap_lookup n xs] at ha'
      have heq : a = epWitnessAlloc n xs := by simpa using ha'.symm
      rw [heq]
      simp only [epWitnessPtr, epWitnessAlloc, Ty.bytes_u32]
      omega
  refine ⟨hgeom, ?_, ?_, ?_⟩
  · intro k hk
    rw [epWitness_read n xs hn hvals (by omega)]
    congr 1
    simp only [epWitnessSlot, if_pos hk]
  · intro k hk1 hk2
    rw [epWitness_read n xs hn hvals (by omega)]
    congr 1
    simp only [epWitnessSlot]
    rw [if_neg (show ¬ k < xs.length by omega)]
  · intro k hk
    exact epWitness_writeFault n xs (by omega)

theorem heapFrame_mono {h h' : Heap} {ex ex' : AllocId → Nat → Prop}
    (hfr : HeapFrame h h' ex)
    (hsub : ∀ id off, ex id off → ex' id off) :
    HeapFrame h h' ex' :=
  heapFrame_mono_aux hfr hsub

theorem heapFrame_union (p : PtrDesc) (h h' : Heap) (a b c : Nat)
    (hab : a ≤ b) (hbc : b ≤ c) :
    HeapFrame h h' (fun id off =>
      (id = p.alloc ∧ p.offset + a * p.elem.bytes ≤ off ∧
        off < p.offset + b * p.elem.bytes) ∨
      (id = p.alloc ∧ p.offset + b * p.elem.bytes ≤ off ∧
        off < p.offset + c * p.elem.bytes)) ↔
    HeapFrame h h' (fun id off => id = p.alloc ∧
      p.offset + a * p.elem.bytes ≤ off ∧ off < p.offset + c * p.elem.bytes) :=
  heapFrame_union_aux p h h' a b c hab hbc

/-- A run's lookup preserves extents in the reverse direction. -/
private theorem writeEntries_extent_rev (p : PtrDesc) (h : Heap) (i : Nat) (xs : List Nat)
    {h' : Heap} (hrun : writeEntries p h i xs = .ok h') {id : AllocId} {a' : Alloc}
    (ha : h'.lookup id = some a') :
    ∃ a, h.lookup id = some a ∧ a'.extent = a.extent := by
  induction xs generalizing i h h' with
  | nil =>
      simp only [writeEntries] at hrun
      cases hrun
      exact ⟨a', ha, rfl⟩
  | cons v vs ih =>
      cases hf : Ptr.writeFault? p h i with
      | some f =>
          have hwerr : Ptr.write? p h i v = .error f := by
            unfold Ptr.write?
            rw [hf]
          simp only [writeEntries, hwerr] at hrun
          cases hrun
      | none =>
          have hw : Ptr.write? p h i v = .ok (storeBytes h p i v) := by
            unfold Ptr.write? storeBytes
            rw [hf]
          have hstep : writeEntries p h i (v :: vs) =
              writeEntries p (storeBytes h p i v) (i + 1) vs := by
            simp only [writeEntries, hw]
          rw [hstep] at hrun
          rcases ih (storeBytes h p i v) (i + 1) hrun ha with ⟨a, ha0, hext⟩
          rcases storeLoop_extent h p.alloc (p.offset + i * p.elem.bytes) v p.elem.bytes 0 id a
            (by simpa [storeBytes] using ha0) with ⟨a0, ha1, hext2⟩
          exact ⟨a0, ha1, hext.trans hext2⟩

/-- The sentinel run's lookup preserves extents in the reverse direction. -/
private theorem writeSentinels_extent_rev (p : PtrDesc) (h : Heap) (start n j : Nat)
    {h' : Heap} (hrun : writeSentinels p h start n j = .ok h') {id : AllocId} {a' : Alloc}
    (ha : h'.lookup id = some a') :
    ∃ a, h.lookup id = some a ∧ a'.extent = a.extent := by
  induction j generalizing h h' with
  | zero =>
      simp only [writeSentinels] at hrun
      cases hrun
      exact ⟨a', ha, rfl⟩
  | succ j ih =>
      cases hf : Ptr.writeFault? p h (start + j) with
      | some f =>
          have hwerr : Ptr.write? p h (start + j) n = .error f := by
            unfold Ptr.write?
            rw [hf]
          simp only [writeSentinels, hwerr] at hrun
          cases hrun
      | none =>
          have hw : Ptr.write? p h (start + j) n = .ok (storeBytes h p (start + j) n) := by
            unfold Ptr.write? storeBytes
            rw [hf]
          have hstep : writeSentinels p h start n (j + 1) =
              writeSentinels p (storeBytes h p (start + j) n) start n j := by
            simp only [writeSentinels, hw]
          rw [hstep] at hrun
          rcases ih (storeBytes h p (start + j) n) hrun ha with ⟨a, ha0, hext⟩
          rcases storeLoop_extent h p.alloc (p.offset + (start + j) * p.elem.bytes) n p.elem.bytes 0 id a
            (by simpa [storeBytes] using ha0) with ⟨a0, ha1, hext2⟩
          exact ⟨a0, ha1, hext.trans hext2⟩

theorem flatProducer_writes_fit {h : Heap} {p : PtrDesc} {cap n : Nat} {xs : List Nat}
    (hpre : EntriesPre h p cap n xs) :
    ∃ h' : Heap, flatProducer p h n xs = .ok h' ∧
      (∀ a : Alloc, h.lookup p.alloc = some a →
        ∃ a' : Alloc, h'.lookup p.alloc = some a' ∧ a'.extent = a.extent) ∧
      HeapFrame h h' (fun id off => id = p.alloc ∧
        p.offset ≤ off ∧ off < p.offset + (xs.length + 8) * p.elem.bytes) := by
  have hgeom := hpre.geom
  have hf0 : ∀ k, k < xs.length → Ptr.writeFault? p h (0 + k) = none := by
    intro k hk
    rw [Nat.zero_add]
    exact hpre.writeFaults k (by omega)
  have hv0 : ∀ k, k < xs.length → xs.getD k 0 < 2 ^ 32 :=
    valuesLt_two_pow hpre.nBound30 hgeom.valuesLt
  obtain ⟨h1, hrun1, hwords⟩ := writeEntries_spec p h 0 xs hgeom.elem_u32 hf0 hv0
  have hf1 : ∀ t, t < 8 → Ptr.writeFault? p h1 (xs.length + t) = none := by
    intro t ht
    rw [hwords.writeFault_eq]
    exact hpre.writeFaults (xs.length + t) (by omega)
  obtain ⟨h2, hrun2, hreads, hbelow, hlive, hwf, hframe⟩ :=
    writeSentinels_spec p h1 xs.length n 8 hgeom.elem_u32 hgeom.nBound hf1
  refine ⟨h2, ?_, ?_, ?_⟩
  · simp only [flatProducer, hrun1, hrun2]
  · intro a ha
    rcases hwords.liveExtent a ha with ⟨a1, ha1, he1⟩
    rcases hlive a1 ha1 with ⟨a2, ha2, he2⟩
    exact ⟨a2, ha2, he2.trans he1⟩
  · have htrans := heapFrame_trans hwords.frame hframe
    have htrans' := heapFrame_of_iff
      (ex := fun id off =>
        (id = p.alloc ∧ p.offset + 0 * p.elem.bytes ≤ off ∧
          off < p.offset + (0 + xs.length) * p.elem.bytes) ∨
        (id = p.alloc ∧ p.offset + xs.length * p.elem.bytes ≤ off ∧
          off < p.offset + (xs.length + 8) * p.elem.bytes))
      (ex' := fun id off =>
        (id = p.alloc ∧ p.offset + 0 * p.elem.bytes ≤ off ∧
          off < p.offset + xs.length * p.elem.bytes) ∨
        (id = p.alloc ∧ p.offset + xs.length * p.elem.bytes ≤ off ∧
          off < p.offset + (xs.length + 8) * p.elem.bytes))
      (by intro id off; simp only [Nat.zero_add]) htrans
    have hunion := (heapFrame_union p h h2 0 xs.length (xs.length + 8)
      (by omega) (by omega)).mp htrans'
    refine heapFrame_mono_aux (hfr := hunion) ?_
    intro id off hmem
    exact ⟨hmem.1, by simpa [Nat.zero_mul] using hmem.2.1, hmem.2.2⟩

theorem flatProducer_entriesRep {h : Heap} {p : PtrDesc} {cap n : Nat} {xs : List Nat}
    (hpre : EntriesPre h p cap n xs) :
    ∃ h' : Heap, flatProducer p h n xs = .ok h' ∧ EntriesRep h' p cap n xs := by
  have hgeom := hpre.geom
  have hf0 : ∀ k, k < xs.length → Ptr.writeFault? p h (0 + k) = none := by
    intro k hk
    rw [Nat.zero_add]
    exact hpre.writeFaults k (by omega)
  have hv0 : ∀ k, k < xs.length → xs.getD k 0 < 2 ^ 32 :=
    valuesLt_two_pow hpre.nBound30 hgeom.valuesLt
  obtain ⟨h1, hrun1, hwords⟩ := writeEntries_spec p h 0 xs hgeom.elem_u32 hf0 hv0
  have hf1 : ∀ t, t < 8 → Ptr.writeFault? p h1 (xs.length + t) = none := by
    intro t ht
    rw [hwords.writeFault_eq]
    exact hpre.writeFaults (xs.length + t) (by omega)
  obtain ⟨h2, hrun2, hreads, hbelow, hlive, hwf, hframe⟩ :=
    writeSentinels_spec p h1 xs.length n 8 hgeom.elem_u32 hgeom.nBound hf1
  have hliveExt : ∀ a : Alloc, h.lookup p.alloc = some a →
      ∃ a' : Alloc, h2.lookup p.alloc = some a' ∧ a'.extent = a.extent := by
    intro a ha
    rcases hwords.liveExtent a ha with ⟨a1, ha1, he1⟩
    rcases hlive a1 ha1 with ⟨a2, ha2, he2⟩
    exact ⟨a2, ha2, he2.trans he1⟩
  refine ⟨h2, ?_, ?_⟩
  · simp only [flatProducer, hrun1, hrun2]
  · have hgeom2 : EntriesGeom h2 p cap n xs := by
      refine ⟨hgeom.elem_u32, hgeom.many, hgeom.writableDesc, hgeom.aligned4,
        hgeom.aligned16, ?_, ?_, hgeom.capacity, hgeom.fit, hgeom.countLe,
        hgeom.valuesLt, hgeom.nBound⟩
      · rcases hgeom.live with ⟨a, ha⟩
        rcases hliveExt a ha with ⟨a', ha', _⟩
        exact ⟨a', ha'⟩
      · intro a ha
        rcases writeSentinels_extent_rev p h1 xs.length n 8 hrun2 ha with ⟨a1, ha1, he1⟩
        rcases writeEntries_extent_rev p h 0 xs hrun1 ha1 with ⟨a0, ha0, he0⟩
        rw [he1, he0]
        exact hgeom.extent a0 ha0
    refine ⟨hgeom2, ?_, ?_, ?_⟩
    · intro k hk
      rw [hbelow k hk]
      simpa using hwords.reads k hk
    · intro k hk1 hk2
      exact hreads k hk1 hk2
    · intro k hk
      have hwf0 : Ptr.writeFault? p h k = none := by
        rcases hgeom.live with ⟨a, ha⟩
        have hbound : p.offset + k * p.elem.bytes + p.elem.bytes ≤ a.extent := by
          have hcap_le : (k + 1) * p.elem.bytes ≤ cap * p.elem.bytes :=
            Nat.mul_le_mul_right _ (by omega)
          have hext := hgeom.extent a ha
          have heq : p.offset + k * p.elem.bytes + p.elem.bytes =
              p.offset + (k + 1) * p.elem.bytes := by
            rw [Nat.succ_mul]
            omega
          omega
        simp only [Ptr.writeFault?, hgeom.writableDesc, Bool.false_eq_true, if_false, ha,
          decide_eq_true_eq, hbound, ite_true]
      rw [hwf k, hwords.writeFault_eq]
      exact hwf0

theorem consumer_read_entry {h : Heap} {p : PtrDesc} {cap n : Nat} {xs : List Nat}
    (hrep : EntriesRep h p cap n xs) {k : Nat} (hk : k < xs.length) :
    Ptr.read? p h k = .ok (xs.getD k 0) ∧ CheckedPtrRead p h k := by
  refine ⟨hrep.«prefix» k hk, ?_⟩
  exact read?_fault_none p h k (hrep.«prefix» k hk)

theorem consumer_read_sentinel {h : Heap} {p : PtrDesc} {cap n : Nat} {xs : List Nat}
    (hrep : EntriesRep h p cap n xs) {k : Nat}
    (hk : xs.length ≤ k) (hk' : k < xs.length + 8) :
    Ptr.read? p h k = .ok n ∧ CheckedPtrRead p h k := by
  refine ⟨hrep.sentinel k hk hk', ?_⟩
  exact read?_fault_none p h k (hrep.sentinel k hk hk')

theorem consumer_flat_guard_entry {h : Heap} {p : PtrDesc} {cap n : Nat} {xs : List Nat}
    (hrep : EntriesRep h p cap n xs) {k : Nat} (hk : k < xs.length) :
    flatEpLoad p h n k = some (xs.getD k 0) := by
  simp only [flatEpLoad, (consumer_read_entry hrep hk).1,
    if_pos (hrep.geom.valuesLt k hk)]

theorem consumer_flat_guard_sentinel {h : Heap} {p : PtrDesc} {cap n : Nat} {xs : List Nat}
    (hrep : EntriesRep h p cap n xs) {k : Nat}
    (hk : xs.length ≤ k) (hk' : k < xs.length + 8) :
    flatEpLoad p h n k = none := by
  simp only [flatEpLoad, (consumer_read_sentinel hrep hk hk').1, Nat.lt_irrefl, if_false]

theorem flatProducer_consumer {h : Heap} {p : PtrDesc} {cap n : Nat} {xs : List Nat}
    (hpre : EntriesPre h p cap n xs) {k : Nat} (hk : k < xs.length) :
    ∃ h' : Heap, flatProducer p h n xs = .ok h' ∧
      Ptr.read? p h' k = .ok (xs.getD k 0) ∧
      flatEpLoad p h' n k = some (xs.getD k 0) := by
  obtain ⟨h', hrun, hrep⟩ := flatProducer_entriesRep hpre
  exact ⟨h', hrun, (consumer_read_entry hrep hk).1, consumer_flat_guard_entry hrep hk⟩

theorem wrongStride_read_value {h : Heap} {p : PtrDesc} {cap n : Nat} {xs : List Nat}
    (hrep : EntriesRep h p cap n xs) (hK : xs.length = 2) :
    Ptr.read? { p with elem := .u64 } h 1 = .ok (n + 2 ^ 32 * n) := by
  have hgeom := hrep.geom
  have hp4 : p.elem.bytes = 4 := by rw [hgeom.elem_u32]; rfl
  have hn : n < 2 ^ 32 := hgeom.nBound
  have hcap : xs.length + 8 ≤ cap := hgeom.fit
  have hs2 : Ptr.read? p h 2 = .ok n := hrep.sentinel 2 (by omega) (by omega)
  have hs3 : Ptr.read? p h 3 = .ok n := hrep.sentinel 3 (by omega) (by omega)
  rcases hgeom.live with ⟨a, ha⟩
  have hext := hgeom.extent a ha
  have hq_off : ({ p with elem := .u64 } : PtrDesc).offset = p.offset := rfl
  have hq_bytes : ({ p with elem := .u64 } : PtrDesc).elem.bytes = 8 := by
    change Ty.bytes .u64 = 8
    rfl
  have hq_alloc : ({ p with elem := .u64 } : PtrDesc).alloc = p.alloc := rfl
  have hfault : Ptr.readFault? ({ p with elem := .u64 }) h 1 = none := by
    rw [readFault?_eq_none_iff ({ p with elem := .u64 }) h 1 a (by rw [hq_alloc]; exact ha)]
    constructor
    · have hext4 : p.offset + cap * 4 ≤ a.extent := by simpa [hp4] using hext
      rw [hq_off, hq_bytes]
      omega
    · intro j hj
      rw [hq_off, hq_bytes] at hj ⊢
      have hf2 := read?_fault_none p h 2 hs2
      have hf3 := read?_fault_none p h 3 hs3
      rcases (readFault?_eq_none_iff p h 2 a ha).mp hf2 with ⟨_, hr2⟩
      rcases (readFault?_eq_none_iff p h 3 a ha).mp hf3 with ⟨_, hr3⟩
      rw [hp4] at hr2 hr3
      by_cases hj4 : j < 4
      · have h := hr2 j hj4
        have hidx : p.offset + 1 * 8 + j = p.offset + 2 * 4 + j := by omega
        rwa [hidx]
      · have h := hr3 (j - 4) (by omega)
        have hidx : p.offset + 1 * 8 + j = p.offset + 3 * 4 + (j - 4) := by omega
        rwa [hidx]
  have hread : Ptr.read? ({ p with elem := .u64 }) h 1 =
      .ok (Ptr.bytesNat a (({ p with elem := .u64 }).offset +
        1 * ({ p with elem := .u64 }).elem.bytes)
        ({ p with elem := .u64 }).elem.bytes) :=
    read?_of_fault_none ({ p with elem := .u64 }) h 1 a (by rw [hq_alloc]; exact ha) hfault
  rw [hread]
  congr 1
  have hv2 : n = Ptr.bytesNat a (p.offset + 2 * p.elem.bytes) p.elem.bytes :=
    read?_value p h 2 hs2 a ha
  have hv3 : n = Ptr.bytesNat a (p.offset + 3 * p.elem.bytes) p.elem.bytes :=
    read?_value p h 3 hs3 a ha
  rw [hp4] at hv2 hv3
  have hidx2 : p.offset + 1 * 8 = p.offset + 2 * 4 := by omega
  have hidx3 : p.offset + 1 * 8 + 4 = p.offset + 3 * 4 := by omega
  have hb2 : Ptr.bytesNat a (p.offset + 1 * 8) 4 = n := by
    rw [hidx2]
    exact hv2.symm
  have hb3 : Ptr.bytesNat a (p.offset + 1 * 8 + 4) 4 = n := by
    rw [hidx3]
    exact hv3.symm
  calc Ptr.bytesNat a (({ p with elem := .u64 }).offset +
        1 * ({ p with elem := .u64 }).elem.bytes)
        ({ p with elem := .u64 }).elem.bytes
      = Ptr.bytesNat a (p.offset + 1 * 8) 8 := by rw [hq_off, hq_bytes]
    _ = Ptr.bytesNat a (p.offset + 1 * 8) 4 +
          2 ^ (8 * 4) * Ptr.bytesNat a (p.offset + 1 * 8 + 4) 4 :=
        bytesNat_add a (p.offset + 1 * 8) 4 4
    _ = n + 2 ^ 32 * n := by
        rw [hb2, hb3]

theorem wrongStride_contract_refuted {h : Heap} {p : PtrDesc} {cap n : Nat} {xs : List Nat}
    (hrep : EntriesRep h p cap n xs) (hK : xs.length = 2) (hn : 0 < n) :
    Ptr.read? { p with elem := .u64 } h 1 ≠ .ok (xs.getD 1 0) := by
  intro he
  have h1 := wrongStride_read_value hrep hK
  rw [h1] at he
  injection he with hv
  have hvlt := hrep.geom.valuesLt 1 (by omega)
  omega

theorem entriesRep_extraSlot_refuted {h : Heap} {p : PtrDesc} {cap n : Nat}
    {xs : List Nat} {stray : Nat}
    (hrep : EntriesRep h p cap n xs) (hstray : stray ≠ n) :
    ¬ EntriesRep h p cap n (xs ++ [stray]) := by
  intro h'
  have hpre := h'.«prefix» xs.length (by simp)
  have hsent := hrep.sentinel xs.length (Nat.le_refl _) (by omega)
  rw [hsent] at hpre
  have hget : (xs ++ [stray]).getD xs.length 0 = stray := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]
    simp
  rw [hget] at hpre
  exact hstray (by injection hpre with h; exact h.symm)

private theorem entryArray_getD_default {doc : List Nat} {n k d : Nat}
    (hk : k < (entryArray doc n).length) :
    (entryArray doc n).getD k d = (entryArray doc n).getD k 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hk]
  rfl

theorem entriesRep_entryArray_prefix {h : Heap} {p : PtrDesc} {cap n : Nat}
    {xs : List Nat} {doc : List Nat}
    (hrep : EntriesRep h p cap n xs)
    (hQ8 : xs = stage1Positions (docU8 doc n))
    {k : Nat} (hk : k < (stage1Positions (docU8 doc n)).length) :
    Ptr.read? p h k = .ok ((entryArray doc n).getD k n) := by
  have hpk : Ptr.read? p h k = .ok ((stage1Positions (docU8 doc n)).getD k 0) := by
    have := hrep.«prefix» k (by rw [hQ8]; exact hk)
    simpa [hQ8] using this
  rw [hpk]
  congr 1
  have hlen : k < (entryArray doc n).length := by
    rw [entryArray_length]
    have := stage1Positions_docU8_length_le doc n
    omega
  rw [entryArray_getD_default (doc := doc) (n := n) (k := k) (d := n) hlen]
  exact (entryArray_getD_real doc n k hk).symm

theorem entriesRep_entryArray_sentinel {h : Heap} {p : PtrDesc} {cap n : Nat}
    {xs : List Nat} {doc : List Nat}
    (hrep : EntriesRep h p cap n xs)
    (hQ8 : xs = stage1Positions (docU8 doc n))
    {k : Nat}
    (hk : (stage1Positions (docU8 doc n)).length ≤ k)
    (hk' : k < (stage1Positions (docU8 doc n)).length + 8) :
    Ptr.read? p h k = .ok ((entryArray doc n).getD k n) := by
  have hpk : Ptr.read? p h k = .ok n := by
    have := hrep.sentinel k (by rw [hQ8]; exact hk) (by rw [hQ8]; exact hk')
    simpa [hQ8] using this
  rw [hpk]
  congr 1
  have hkn : k < n + 8 := by
    have := stage1Positions_docU8_length_le doc n
    omega
  have hlen : k < (entryArray doc n).length := by
    rw [entryArray_length]
    exact hkn
  rw [entryArray_getD_default (doc := doc) (n := n) (k := k) (d := n) hlen]
  exact (entryArray_sentinel doc n k hk hkn).symm

theorem entriesRep_read_of_spec {h : Heap} {p : PtrDesc} {cap n : Nat}
    {xs : List Nat} {doc : List Nat}
    (hrep : EntriesRep h p cap n xs)
    (hQ8 : xs = stage1Positions (docU8 doc n))
    {ep : List Nat} (hspec : Spec doc n ep)
    {k : Nat} (hk : k < (stage1Positions (docU8 doc n)).length) :
    Ptr.read? p h k = .ok (ep.getD k n) := by
  rw [hspec]
  exact entriesRep_entryArray_prefix hrep hQ8 hk

theorem epWitness_entriesRep :
    EntriesRep (epWitnessHeap 2 [0, 1]) (epWitnessPtr 2)
      (blockCount 2 * 64 + 8) 2 [0, 1] :=
  witnessHeap_entriesRep 2 [0, 1] (by decide) (by
    intro k hk
    have hk2 : k < 2 := by simpa using hk
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl <;> decide) (by decide)

theorem epWitness_pre :
    EntriesPre (epPreHeap 2) (epWitnessPtr 2)
      (blockCount 2 * 64 + 8) 2 [0, 1] := by
  have hbc : blockCount 2 = 1 := by decide
  have hcapfit : [0, 1].length + 8 ≤ blockCount 2 * 64 + 8 := by
    rw [hbc]
    decide
  have hgeom : EntriesGeom (epPreHeap 2) (epWitnessPtr 2)
      (blockCount 2 * 64 + 8) 2 [0, 1] := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl, hcapfit, by decide, ?_,
      by decide⟩
    · exact ⟨epPreAlloc 2, by simpa [epWitnessPtr] using epPreHeap_lookup 2⟩
    · intro a ha
      have ha' : (epPreHeap 2).lookup 0 = some a := by simpa [epWitnessPtr] using ha
      rw [epPreHeap_lookup 2] at ha'
      have heq : a = epPreAlloc 2 := by simpa using ha'.symm
      rw [heq]
      simp only [epWitnessPtr, epPreAlloc, Ty.bytes_u32]
      omega
    · intro k hk
      have hk2 : k < 2 := by simpa using hk
      have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with rfl | rfl <;> decide
  refine ⟨hgeom, by decide, ?_⟩
  intro k hk
  have hb : 0 + k * 4 + 4 ≤ 4 * (blockCount 2 * 64 + 8) := by
    rw [hbc]
    have hk10 : k < 10 := by simpa using hk
    omega
  simp only [Ptr.writeFault?, epWitnessPtr, Ty.bytes_u32, Bool.false_eq_true, if_false,
    epPreHeap_lookup 2, epPreAlloc, decide_eq_true_eq, hb, ite_true]

theorem epWitness_producerConsumer :
    ∃ h' : Heap,
      flatProducer (epWitnessPtr 2) (epPreHeap 2) 2 [0, 1] = .ok h' ∧
      Ptr.read? (epWitnessPtr 2) h' 0 = .ok 0 ∧
      Ptr.read? (epWitnessPtr 2) h' 1 = .ok 1 ∧
      Ptr.read? (epWitnessPtr 2) h' 2 = .ok 2 ∧
      flatEpLoad (epWitnessPtr 2) h' 2 0 = some 0 ∧
      flatEpLoad (epWitnessPtr 2) h' 2 2 = none := by
  obtain ⟨h', hrun, hrep⟩ := flatProducer_entriesRep (hpre := epWitness_pre)
  refine ⟨h', hrun, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using (consumer_read_entry hrep (k := 0) (by decide)).1
  · simpa using (consumer_read_entry hrep (k := 1) (by decide)).1
  · exact (consumer_read_sentinel hrep (k := 2) (by decide) (by decide)).1
  · simpa using consumer_flat_guard_entry hrep (k := 0) (by decide)
  · exact consumer_flat_guard_sentinel hrep (k := 2) (by decide) (by decide)

theorem epWitness_wrongStride :
    Ptr.read? (wrongStridePtr 2) (epWitnessHeap 2 [0, 1]) 1 = .ok 8589934594 ∧
    (8589934594 : Nat) ≠ 1 := by
  have h := wrongStride_read_value (hrep := epWitness_entriesRep) (hK := rfl)
  have hval : (2 + 2 ^ 32 * 2 : Nat) = 8589934594 := by decide
  rw [hval] at h
  exact ⟨h, by decide⟩

theorem epWitness_extraSlot :
    EntriesRep (epWitnessHeap 3 [0, 1]) (epWitnessPtr 3)
        (blockCount 3 * 64 + 8) 3 [0, 1] ∧
      ¬ EntriesRep (epWitnessHeap 3 [0, 1]) (epWitnessPtr 3)
        (blockCount 3 * 64 + 8) 3 ([0, 1] ++ [2]) := by
  have hrep : EntriesRep (epWitnessHeap 3 [0, 1]) (epWitnessPtr 3)
      (blockCount 3 * 64 + 8) 3 [0, 1] :=
    witnessHeap_entriesRep 3 [0, 1] (by decide) (by
      intro k hk
      have hk2 : k < 2 := by simpa using hk
      have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with rfl | rfl <;> decide) (by decide)
  exact ⟨hrep, entriesRep_extraSlot_refuted hrep (by decide)⟩

theorem epWitness_modelBridge :
    Spec [0x5B, 0x30, 0x5D] 3 (entryArray [0x5B, 0x30, 0x5D] 3) ∧
    Ptr.read? (epWitnessPtr 3)
      (epWitnessHeap 3 (stage1Positions (docU8 [0x5B, 0x30, 0x5D] 3))) 0 =
        .ok ((entryArray [0x5B, 0x30, 0x5D] 3).getD 0 3) ∧
    Ptr.read? (epWitnessPtr 3)
      (epWitnessHeap 3 (stage1Positions (docU8 [0x5B, 0x30, 0x5D] 3)))
      ((stage1Positions (docU8 [0x5B, 0x30, 0x5D] 3)).length) = .ok 3 := by
  have hrep : EntriesRep (epWitnessHeap 3 (stage1Positions (docU8 [0x5B, 0x30, 0x5D] 3)))
      (epWitnessPtr 3) (blockCount 3 * 64 + 8) 3
      (stage1Positions (docU8 [0x5B, 0x30, 0x5D] 3)) :=
    witnessHeap_entriesRep 3 _ (stage1Positions_docU8_length_le _ 3) (by
      intro k hk
      have hmem : (stage1Positions (docU8 [0x5B, 0x30, 0x5D] 3)).getD k 0 ∈
          stage1Positions (docU8 [0x5B, 0x30, 0x5D] 3) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
        exact List.getElem_mem hk
      exact stage1Positions_docU8_lt _ 3 hmem) (by decide)
  refine ⟨rfl, ?_, ?_⟩
  · exact entriesRep_entryArray_prefix hrep rfl (k := 0) (by decide)
  · have hread := entriesRep_entryArray_sentinel hrep rfl (Nat.le_refl _) (by omega)
    have hval : (entryArray [0x5B, 0x30, 0x5D] 3).getD
        (stage1Positions (docU8 [0x5B, 0x30, 0x5D] 3)).length 3 = 3 := by
      have hkn : (stage1Positions (docU8 [0x5B, 0x30, 0x5D] 3)).length < 3 + 8 := by
        have := stage1Positions_docU8_length_le [0x5B, 0x30, 0x5D] 3
        omega
      have hlen : (stage1Positions (docU8 [0x5B, 0x30, 0x5D] 3)).length <
          (entryArray [0x5B, 0x30, 0x5D] 3).length := by
        rw [entryArray_length]
        exact hkn
      rw [entryArray_getD_default (doc := [0x5B, 0x30, 0x5D]) (n := 3)
        (k := (stage1Positions (docU8 [0x5B, 0x30, 0x5D] 3)).length) (d := 3) hlen]
      exact entryArray_sentinel [0x5B, 0x30, 0x5D] 3 _ (Nat.le_refl _) hkn
    exact hread.trans (congrArg Except.ok hval)

end Zigolean.ParserProof.Compiled

#print axioms Zigolean.ParserProof.Compiled.bytesNat_add
#print axioms Zigolean.ParserProof.Compiled.bytesNat_of_wordByte_u32
#print axioms Zigolean.ParserProof.Compiled.storeBytes_lookup_some
#print axioms Zigolean.ParserProof.Compiled.storeBytes_lookup_none
#print axioms Zigolean.ParserProof.Compiled.storeBytes_lookup_frame
#print axioms Zigolean.ParserProof.Compiled.storeBytes_byte?_self_u32
#print axioms Zigolean.ParserProof.Compiled.storeBytes_initialized_self_u32
#print axioms Zigolean.ParserProof.Compiled.storeBytes_byte?_frame
#print axioms Zigolean.ParserProof.Compiled.storeBytes_initialized_frame
#print axioms Zigolean.ParserProof.Compiled.readFault?_eq_none_iff
#print axioms Zigolean.ParserProof.Compiled.read?_value
#print axioms Zigolean.ParserProof.Compiled.read?_fault_none
#print axioms Zigolean.ParserProof.Compiled.read?_storeBytes_self_u32
#print axioms Zigolean.ParserProof.Compiled.readFault?_storeBytes_ne_u32
#print axioms Zigolean.ParserProof.Compiled.read?_storeBytes_ne_u32
#print axioms Zigolean.ParserProof.Compiled.writeFault?_storeBytes
#print axioms Zigolean.ParserProof.Compiled.heapFrame_trans
#print axioms Zigolean.ParserProof.Compiled.writeEntries_spec
#print axioms Zigolean.ParserProof.Compiled.writeSentinels_spec
#print axioms Zigolean.ParserProof.Compiled.epAddr_u32
#print axioms Zigolean.ParserProof.Compiled.valuesLt_two_pow
#print axioms Zigolean.ParserProof.Compiled.entriesRep_readFault
#print axioms Zigolean.ParserProof.Compiled.entriesRep_checkedPtrRead
#print axioms Zigolean.ParserProof.Compiled.witnessHeap_entriesRep
#print axioms Zigolean.ParserProof.Compiled.heapFrame_mono
#print axioms Zigolean.ParserProof.Compiled.heapFrame_union
#print axioms Zigolean.ParserProof.Compiled.flatProducer_writes_fit
#print axioms Zigolean.ParserProof.Compiled.flatProducer_entriesRep
#print axioms Zigolean.ParserProof.Compiled.consumer_read_entry
#print axioms Zigolean.ParserProof.Compiled.consumer_read_sentinel
#print axioms Zigolean.ParserProof.Compiled.consumer_flat_guard_entry
#print axioms Zigolean.ParserProof.Compiled.consumer_flat_guard_sentinel
#print axioms Zigolean.ParserProof.Compiled.flatProducer_consumer
#print axioms Zigolean.ParserProof.Compiled.wrongStride_read_value
#print axioms Zigolean.ParserProof.Compiled.wrongStride_contract_refuted
#print axioms Zigolean.ParserProof.Compiled.entriesRep_extraSlot_refuted
#print axioms Zigolean.ParserProof.Compiled.entriesRep_entryArray_prefix
#print axioms Zigolean.ParserProof.Compiled.entriesRep_entryArray_sentinel
#print axioms Zigolean.ParserProof.Compiled.entriesRep_read_of_spec
#print axioms Zigolean.ParserProof.Compiled.epWitness_entriesRep
#print axioms Zigolean.ParserProof.Compiled.epWitness_pre
#print axioms Zigolean.ParserProof.Compiled.epWitness_producerConsumer
#print axioms Zigolean.ParserProof.Compiled.epWitness_wrongStride
#print axioms Zigolean.ParserProof.Compiled.epWitness_extraSlot
#print axioms Zigolean.ParserProof.Compiled.epWitness_modelBridge
