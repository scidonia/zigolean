import Zigolean.Writer.PushRecSource
import Zigolean.JsonSurface.DenoteExt.Simulation
import Zigolean.JsonSurface.DenoteExt.Core
import Zigolean.JsonSurface.Writer.Fixture

namespace Zigolean.Writer

open Zigolean.Core
open Zigolean.Semantics.Model
open Zigolean.JsonSurface.DenoteExt
open Zigolean.JsonSurface.Writer (writerLocals writerHeap writerRecDesc writerCountDesc)

/-!
# Total correctness of the pinned `pushRec`

`pushRec_total_correct` is about the Lean model's execution of the resolved
body of the pinned source: Lean-LLVM
`89250da2e85080b0c4aaa4a8da87fc96863eea6c`, file
`kernel/json/zig/walk.zig` lines 425-428, four-line sha256
`314555796ce2a3d5cc076d91bd88e3c12be93687cbf16be6be52e8255b079055`.

Proved here: termination, normal void return, the count increment, the
initialised prefix ending in the packed record, and preservation of every byte
and initialisation bit outside the written slot and count cell, for every state
satisfying `PushRecPre`.

Assumed, not proved here: stock Zig 0.17.1 preserves the intended source
semantics for this defined body at the pinned `x86_64-linux-gnu` target and
`ReleaseFast` mode; the model's pointer, byte, and word semantics agree with
the intended Zig memory model; the parser/resolver faithfully denote the pinned
bytes (the pin and the build-time parse guard are the evidence, not this
theorem). `pushRec` calls no extern and links no helper, so no ABI or
linked-extern contract is assumed. The stronger span conditions of the abstract
JSON tape and the establishment of `PushRecPre` are caller obligations and are
not assumed by this theorem.
-/


/-! ## Memory helpers -/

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

private theorem readFault?_eq_none_iff (p : PtrDesc) (h : Heap) (i : Nat) (a : Alloc)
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

private theorem storeBytes_byte?_frame (h : Heap) (p : PtrDesc) (i : Nat) (v : Nat)
    {id : AllocId} {off : Nat} (hnot : ¬ InElem p i id off) :
    (storeBytes h p i v).byte? id off = h.byte? id off := by
  simpa [storeBytes] using
    storeLoop_byte?_frame h p.alloc (p.offset + i * p.elem.bytes) v p.elem.bytes 0 id off hnot

private theorem storeBytes_initialized_frame (h : Heap) (p : PtrDesc) (i : Nat) (v : Nat)
    {id : AllocId} {off : Nat} (hnot : ¬ InElem p i id off) :
    (storeBytes h p i v).initialized id off = h.initialized id off := by
  simpa [storeBytes] using
    storeLoop_initialized_frame h p.alloc (p.offset + i * p.elem.bytes) v p.elem.bytes 0 id off hnot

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

private theorem storeBytes_byte?_self (h : Heap) (p : PtrDesc) (i : Nat) (v : Nat)
    (hp : p.elem = .u64) (j : Nat) (hj : j < 8)
    (hlive : ∃ a, h.lookup p.alloc = some a)
    (hext : ∀ a, h.lookup p.alloc = some a →
      p.offset + i * p.elem.bytes + j < a.extent) :
    (storeBytes h p i v).byte? p.alloc (p.offset + i * p.elem.bytes + j) =
      some (wordByte v j) := by
  have hp8 : p.elem.bytes = 8 := by rw [hp]; rfl
  have h := storeLoop_byte?_write h p.alloc (p.offset + i * p.elem.bytes) v
    p.elem.bytes 0 (p.offset + i * p.elem.bytes + j)
    (by omega) (by omega) hlive hext
  simpa [storeBytes, Nat.add_sub_cancel_left] using h

private theorem storeBytes_initialized_self (h : Heap) (p : PtrDesc) (i : Nat) (v : Nat)
    (hp : p.elem = .u64) (j : Nat) (hj : j < 8)
    (hlive : ∃ a, h.lookup p.alloc = some a)
    (hext : ∀ a, h.lookup p.alloc = some a →
      p.offset + i * p.elem.bytes + j < a.extent) :
    (storeBytes h p i v).initialized p.alloc (p.offset + i * p.elem.bytes + j) = true := by
  have hp8 : p.elem.bytes = 8 := by rw [hp]; rfl
  have h := storeLoop_initialized_write h p.alloc (p.offset + i * p.elem.bytes) v
    p.elem.bytes 0 (p.offset + i * p.elem.bytes + j)
    (by omega) (by omega) hlive hext
  simpa [storeBytes] using h

private theorem bytesNat_of_wordByte (a : Alloc) (base v : Nat)
    (hb : ∀ j, j < 8 → a.bytes (base + j) = wordByte v j) :
    Ptr.bytesNat a base 8 = v % 2 ^ 64 := by
  simp only [Ptr.bytesNat, hb 0 (by decide), hb 1 (by decide), hb 2 (by decide),
    hb 3 (by decide), hb 4 (by decide), hb 5 (by decide), hb 6 (by decide),
    hb 7 (by decide)]
  simp only [wordByte, UInt8.toNat_ofNat', Nat.shiftLeft_eq', Nat.shiftLeft_eq,
    Nat.shiftRight_eq', Nat.shiftRight_eq_div_pow, Nat.reducePow]
  omega


private theorem read?_fault_none (p : PtrDesc) (h : Heap) (i : Nat) {w : Nat}
    (hr : Ptr.read? p h i = .ok w) : Ptr.readFault? p h i = none := by
  unfold Ptr.read? at hr
  cases hf : Ptr.readFault? p h i with
  | none => rfl
  | some f => simp [hf] at hr

private theorem read?_of_fault_none (p : PtrDesc) (h : Heap) (i : Nat) (a : Alloc)
    (ha : h.lookup p.alloc = some a) (hf : Ptr.readFault? p h i = none) :
    Ptr.read? p h i = .ok (Ptr.bytesNat a (p.offset + i * p.elem.bytes) p.elem.bytes) := by
  unfold Ptr.read?
  rw [hf]
  simp only [ha]

private theorem read?_value (p : PtrDesc) (h : Heap) (i : Nat) {w : Nat}
    (hr : Ptr.read? p h i = .ok w) (a : Alloc) (ha : h.lookup p.alloc = some a) :
    w = Ptr.bytesNat a (p.offset + i * p.elem.bytes) p.elem.bytes := by
  have hf := read?_fault_none p h i hr
  have h := read?_of_fault_none p h i a ha hf
  rw [h] at hr
  injection hr with hw
  exact hw.symm

private theorem lookup_live_of_readFault_none (p : PtrDesc) (h : Heap) (i : Nat)
    (hf : Ptr.readFault? p h i = none) : ∃ a, h.lookup p.alloc = some a := by
  unfold Ptr.readFault? at hf
  cases hl : h.lookup p.alloc with
  | none => simp [hl] at hf
  | some a => exact ⟨a, rfl⟩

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

private theorem storeBytes_lookup_some (h : Heap) (p : PtrDesc) (i v : Nat)
    (id : AllocId) (a : Alloc) (ha : h.lookup id = some a) :
    ∃ a', (storeBytes h p i v).lookup id = some a' ∧ a'.extent = a.extent := by
  simpa [storeBytes] using storeLoop_lookup_some h p.alloc (p.offset + i * p.elem.bytes)
    v p.elem.bytes 0 id a ha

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

private theorem storeBytes_lookup_none (h : Heap) (p : PtrDesc) (i v : Nat)
    (id : AllocId) (ha : h.lookup id = none) :
    (storeBytes h p i v).lookup id = none := by
  simpa [storeBytes] using storeLoop_lookup_none h p.alloc (p.offset + i * p.elem.bytes)
    v p.elem.bytes 0 id ha

private theorem writeFault?_storeBytes (h : Heap) (p q : PtrDesc) (i v : Nat) :
    Ptr.writeFault? p (storeBytes h q i v) 0 = Ptr.writeFault? p h 0 := by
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


private theorem packedWord_lt_two_pow_64 (tag start stop : Nat)
    (ht : tag < 2 ^ 4) (hs : start < 2 ^ 30) (hp : stop < 2 ^ 30) :
    Zigolean.JsonSurface.Writer.packedWord tag start stop < 2 ^ 64 := by
  have h1 : start <<< 4 < 2 ^ 34 := by
    rw [Nat.shiftLeft_eq]
    calc start * 2 ^ 4 < 2 ^ 30 * 2 ^ 4 := Nat.mul_lt_mul_of_pos_right hs (by decide)
      _ = 2 ^ 34 := by rw [← Nat.pow_add]
  have h2 : stop <<< 34 < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq]
    calc stop * 2 ^ 34 < 2 ^ 30 * 2 ^ 34 := Nat.mul_lt_mul_of_pos_right hp (by decide)
      _ = 2 ^ 64 := by rw [← Nat.pow_add]
  have htag : tag < 2 ^ 34 := Nat.lt_trans ht (Nat.pow_lt_pow_right (by decide) (by omega))
  have hmid : tag ||| (start <<< 4) < 2 ^ 34 := Nat.or_lt_two_pow htag h1
  have hmid' : tag ||| (start <<< 4) < 2 ^ 64 :=
    Nat.lt_trans hmid (Nat.pow_lt_pow_right (by decide) (by omega))
  unfold Zigolean.JsonSurface.Writer.packedWord
  exact Nat.or_lt_two_pow hmid' h2

private theorem read?_storeBytes_self (h : Heap) (p : PtrDesc) (i v : Nat)
    (hp : p.elem = .u64) (hv : v < 2 ^ 64)
    (hwf : Ptr.writeFault? p h i = none) :
    Ptr.read? p (storeBytes h p i v) i = .ok v := by
  have hp8 : p.elem.bytes = 8 := by rw [hp]; rfl
  rcases writeFault?_none_extent p h i hwf with ⟨a, ha, hbound⟩
  rcases storeBytes_lookup_some h p i v p.alloc a ha with ⟨a', ha', hext⟩
  have hbound8 : p.offset + i * p.elem.bytes + p.elem.bytes ≤ a'.extent := by
    rw [hext]; exact hbound
  have hboundN : p.offset + i * 8 + 8 ≤ a'.extent := by rwa [hp8] at hbound8
  have hbyte : ∀ t, t < 8 → a'.bytes (p.offset + i * p.elem.bytes + t) = wordByte v t := by
    intro t ht
    have hext0 : ∀ a0, h.lookup p.alloc = some a0 →
        p.offset + i * p.elem.bytes + t < a0.extent := by
      intro a0 ha0
      rw [ha] at ha0
      have heq : a0 = a := by simpa using ha0.symm
      rw [heq]
      rw [hp8] at hbound ⊢
      omega
    have hbit : (storeBytes h p i v).byte? p.alloc
        (p.offset + i * p.elem.bytes + t) = some (wordByte v t) :=
      storeBytes_byte?_self h p i v hp t ht ⟨a, ha⟩ hext0
    rcases bytes_of_byte?_some (storeBytes h p i v) p.alloc
      (p.offset + i * p.elem.bytes + t) (wordByte v t) hbit with ⟨a3, ha3, hb3⟩
    rw [ha'] at ha3
    have heq : a3 = a' := by simpa using ha3.symm
    rw [heq] at hb3
    exact hb3
  have hinit : ∀ t, t < 8 → a'.readable (p.offset + i * p.elem.bytes + t) = true := by
    intro t ht
    have hext0 : ∀ a0, h.lookup p.alloc = some a0 →
        p.offset + i * p.elem.bytes + t < a0.extent := by
      intro a0 ha0
      rw [ha] at ha0
      have heq : a0 = a := by simpa using ha0.symm
      rw [heq]
      rw [hp8] at hbound ⊢
      omega
    have hbit := storeBytes_initialized_self h p i v hp t ht ⟨a, ha⟩ hext0
    rw [initialized_of_lookup (storeBytes h p i v) p.alloc a' ha'
      (p.offset + i * p.elem.bytes + t)] at hbit
    exact hbit
  have hf : Ptr.readFault? p (storeBytes h p i v) i = none := by
    rw [readFault?_eq_none_iff p (storeBytes h p i v) i a' ha']
    refine ⟨?_, ?_⟩
    · rw [hp8] at hbound8 ⊢
      exact hbound8
    · intro t ht
      rw [hp8] at ht
      exact hinit t ht
  have hbytes : Ptr.bytesNat a' (p.offset + i * p.elem.bytes) 8 = v := by
    have h := bytesNat_of_wordByte a' (p.offset + i * p.elem.bytes) v hbyte
    rw [h, Nat.mod_eq_of_lt hv]
  rw [read?_of_fault_none p (storeBytes h p i v) i a' ha' hf]
  rw [hp8] at hbytes ⊢
  rw [hbytes]

/-- The store loop leaves the lookup of an allocation it never writes unchanged. -/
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

private theorem storeBytes_lookup_frame (h : Heap) (p q : PtrDesc) (i v : Nat)
    (hne : p.alloc ≠ q.alloc) :
    (storeBytes h q i v).lookup p.alloc = h.lookup p.alloc := by
  simpa [storeBytes] using
    storeLoop_lookup_frame h q.alloc (q.offset + i * q.elem.bytes) v q.elem.bytes 0
      p.alloc hne

/-- A store through a different allocation leaves the read unchanged. -/
private theorem read?_storeBytes_of_alloc_ne (h : Heap) (p q : PtrDesc) (i j v : Nat)
    (hne : p.alloc ≠ q.alloc) :
    Ptr.read? p (storeBytes h q i v) j = Ptr.read? p h j := by
  unfold Ptr.read? Ptr.readFault?
  rw [storeBytes_lookup_frame h p q i v hne]

/-- Two initialisation rows agree bytewise on a range. -/
private theorem uninit?_congr (a a' : Alloc) (base n : Nat)
    (h : ∀ t, t < n → a'.readable (base + t) = a.readable (base + t)) :
    Ptr.uninit? a' base n = Ptr.uninit? a base n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [Ptr.uninit?]
      rw [h n (Nat.lt_succ_self n), ih (fun t ht => h t (Nat.lt_succ_of_lt ht))]

/-- The fault check of a read is unchanged by a store at another element of the
same `u64` pointer. -/
private theorem readFault?_storeBytes_ne (h : Heap) (p : PtrDesc) (i j : Nat) (v : Nat)
    (hp : p.elem = .u64) (hij : j ≠ i) :
    Ptr.readFault? p (storeBytes h p i v) j = Ptr.readFault? p h j := by
  have hp8 : p.elem.bytes = 8 := by rw [hp]; rfl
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
        rw [hp8] at ht
        have hnot : ¬ InElem p i p.alloc (p.offset + j * p.elem.bytes + t) := by
          intro hw
          simp only [InElem] at hw
          rw [hp8] at hw
          omega
        rw [← initialized_of_lookup (storeBytes h p i v) p.alloc a' ha'
              (p.offset + j * p.elem.bytes + t),
            storeBytes_initialized_frame h p i v hnot,
            initialized_of_lookup h p.alloc a hl (p.offset + j * p.elem.bytes + t)]
      · simp [hc]

/-- A store at one element of a `u64` pointer leaves a read at another element
unchanged. -/
private theorem read?_storeBytes_ne (h : Heap) (p : PtrDesc) (i j : Nat) (v : Nat)
    (hp : p.elem = .u64) (hij : j ≠ i) :
    Ptr.read? p (storeBytes h p i v) j = Ptr.read? p h j := by
  have hp8 : p.elem.bytes = 8 := by rw [hp]; rfl
  have hf := readFault?_storeBytes_ne h p i j v hp hij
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
        rw [hp8]
        have hbytes : Ptr.bytesNat a' (p.offset + j * 8) 8 =
            Ptr.bytesNat a (p.offset + j * 8) 8 := by
          apply bytesNat_congr
          intro t ht
          rcases (readFault?_eq_none_iff p h j a hl).mp hfj with ⟨hb, hr⟩
          rw [hp8] at hb
          have hlt : p.offset + j * 8 + t < a.extent := by omega
          have hlt' : p.offset + j * 8 + t < a'.extent := by rw [hext]; exact hlt
          have hb1 : h.byte? p.alloc (p.offset + j * 8 + t) =
              some (a.bytes (p.offset + j * 8 + t)) :=
            byte?_of_lookup h p.alloc a hl _ hlt
          have hb2 : (storeBytes h p i v).byte? p.alloc (p.offset + j * 8 + t) =
              some (a'.bytes (p.offset + j * 8 + t)) :=
            byte?_of_lookup (storeBytes h p i v) p.alloc a' ha' _ hlt'
          have hnot : ¬ InElem p i p.alloc (p.offset + j * 8 + t) := by
            intro hw
            simp only [InElem] at hw
            rw [hp8] at hw
            omega
          have hs : some (a'.bytes (p.offset + j * 8 + t)) =
              some (a.bytes (p.offset + j * 8 + t)) := by
            rw [← hb2, storeBytes_byte?_frame h p i v hnot, hb1]
          exact Option.some.inj hs
        rw [hbytes]
      · cases hfj' : Ptr.readFault? p h j with
        | none => exact absurd hfj' hfj
        | some f =>
            have hfs : Ptr.readFault? p (storeBytes h p i v) j = some f := by
              rw [hf, hfj']
            simp only [Ptr.read?, hfj', hfs]

/-- The same frame in the shifted-pointer presentation the body's store uses. -/
private theorem read?_storeBytes_shift_ne (h : Heap) (p : PtrDesc) (i j : Nat) (v : Nat)
    (hp : p.elem = .u64) (hij : j ≠ i) :
    Ptr.read? p (storeBytes h { p with offset := p.offset + i * p.elem.bytes } 0 v) j =
      Ptr.read? p h j := by
  have heq : storeBytes h { p with offset := p.offset + i * p.elem.bytes } 0 v =
      storeBytes h p i v := by
    simp [storeBytes, Nat.zero_mul, Nat.add_zero]
  rw [heq]
  exact read?_storeBytes_ne h p i j v hp hij

/-- A store through element `i` of `q` leaves a read of element `j` of `p`
unchanged when the two `u64` byte ranges are disjoint. -/
private theorem read?_storeBytes_disjoint (h : Heap) (p q : PtrDesc) (i j v : Nat)
    (hp : p.elem = .u64) (hq : q.elem = .u64)
    (hd : ElemDisjoint q i p j) :
    Ptr.read? p (storeBytes h q i v) j = Ptr.read? p h j := by
  by_cases hne : q.alloc = p.alloc
  · have hp8 : p.elem.bytes = 8 := by rw [hp]; rfl
    have hq8 : q.elem.bytes = 8 := by rw [hq]; rfl
    have hrange : q.offset + i * q.elem.bytes + q.elem.bytes ≤
          p.offset + j * p.elem.bytes ∨
        p.offset + j * p.elem.bytes + p.elem.bytes ≤ q.offset + i * q.elem.bytes := by
      rcases hd with hd | hd | hd
      · exact absurd hne hd
      · exact Or.inl hd
      · exact Or.inr hd
    have hf : Ptr.readFault? p (storeBytes h q i v) j = Ptr.readFault? p h j := by
      cases hl : h.lookup p.alloc with
      | none =>
          have hH : (storeBytes h q i v).lookup p.alloc = none :=
            storeBytes_lookup_none h q i v p.alloc hl
          simp only [Ptr.readFault?, hH, hl]
      | some a =>
          rcases storeBytes_lookup_some h q i v p.alloc a hl with ⟨a', ha', hext⟩
          simp only [Ptr.readFault?, ha', hl, hext]
          by_cases hc : decide (p.offset + j * p.elem.bytes + p.elem.bytes ≤ a.extent) = true
          · simp only [hc]
            apply uninit?_congr
            intro t ht
            rw [hp8] at ht
            have hnot : ¬ InElem q i p.alloc (p.offset + j * p.elem.bytes + t) := by
              intro hw
              simp only [InElem] at hw
              rcases hw with ⟨-, hlo, hhi⟩
              rcases hrange with hr | hr
              · rw [hq8, hp8] at hr hlo hhi
                omega
              · rw [hq8, hp8] at hr hlo hhi
                omega
            rw [← initialized_of_lookup (storeBytes h q i v) p.alloc a' ha'
                  (p.offset + j * p.elem.bytes + t),
                storeBytes_initialized_frame h q i v hnot,
                initialized_of_lookup h p.alloc a hl (p.offset + j * p.elem.bytes + t)]
          · simp [hc]
    cases hl : h.lookup p.alloc with
    | none =>
        have hH2 : h.lookup q.alloc = none := by
          rw [hne]
          exact hl
        have hH : (storeBytes h q i v).lookup p.alloc = none := by
          rw [← hne]
          exact storeBytes_lookup_none h q i v q.alloc hH2
        simp only [Ptr.read?, Ptr.readFault?, hl, hH]
    | some a =>
        rcases storeBytes_lookup_some h q i v p.alloc a hl with ⟨a', ha', hext⟩
        by_cases hfj : Ptr.readFault? p h j = none
        · have hfs : Ptr.readFault? p (storeBytes h q i v) j = none := by
            rw [hf]; exact hfj
          rw [read?_of_fault_none p (storeBytes h q i v) j a' ha' hfs,
              read?_of_fault_none p h j a hl hfj]
          rw [hp8]
          have hbytes : Ptr.bytesNat a' (p.offset + j * 8) 8 =
              Ptr.bytesNat a (p.offset + j * 8) 8 := by
            apply bytesNat_congr
            intro t ht
            rcases (readFault?_eq_none_iff p h j a hl).mp hfj with ⟨hb, _⟩
            rw [hp8] at hb
            have hlt : p.offset + j * 8 + t < a.extent := by omega
            have hlt' : p.offset + j * 8 + t < a'.extent := by rw [hext]; exact hlt
            have hnot : ¬ InElem q i p.alloc (p.offset + j * 8 + t) := by
              intro hw
              simp only [InElem] at hw
              rcases hw with ⟨-, hlo, hhi⟩
              rcases hrange with hr | hr
              · rw [hq8, hp8] at hr
                rw [hq8] at hlo hhi
                omega
              · rw [hq8, hp8] at hr
                rw [hq8] at hlo hhi
                omega
            have hb1 : h.byte? p.alloc (p.offset + j * 8 + t) =
                some (a.bytes (p.offset + j * 8 + t)) :=
              byte?_of_lookup h p.alloc a hl _ hlt
            have hb2 : (storeBytes h q i v).byte? p.alloc (p.offset + j * 8 + t) =
                some (a'.bytes (p.offset + j * 8 + t)) :=
              byte?_of_lookup (storeBytes h q i v) p.alloc a' ha' _ hlt'
            have hs : some (a'.bytes (p.offset + j * 8 + t)) =
                some (a.bytes (p.offset + j * 8 + t)) := by
              rw [← hb2, storeBytes_byte?_frame h q i v hnot, hb1]
            exact Option.some.inj hs
          rw [hbytes]
        · cases hfj' : Ptr.readFault? p h j with
          | none => exact absurd hfj' hfj
          | some f =>
              have hfs : Ptr.readFault? p (storeBytes h q i v) j = some f := by
                rw [hf, hfj']
              simp only [Ptr.read?, hfj', hfs]
  · exact read?_storeBytes_of_alloc_ne h p q i j v (fun hh => hne hh.symm)

/-- Reading element `0` of a pointer shifted by `k` elements is reading element
`k` of the pointer. -/
private theorem read?_shift (p : PtrDesc) (h : Heap) (k : Nat) :
    Ptr.read? { p with offset := p.offset + k * p.elem.bytes } h 0 = Ptr.read? p h k := by
  simp only [Ptr.read?, Ptr.readFault?, Nat.zero_mul, Nat.add_zero]

private theorem getD_append_left {α : Type} (l₁ l₂ : List α) (i : Nat) (d : α)
    (h : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem getD_append_self {α : Type} (l : List α) (a d : α) :
    (l ++ [a]).getD l.length d = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]
  simp

/-- The slot store of the writer is within the tape's extent. -/
private theorem writeFault?_shift_none (h : Heap) (p : PtrDesc) (k capacity : Nat)
    (hp : p.elem = .u64) (hw : p.isConst = false)
    (hroom : Zigolean.JsonSurface.Writer.room k capacity)
    (hext : ∃ a, h.lookup p.alloc = some a ∧
      p.offset + capacity * p.elem.bytes ≤ a.extent) :
    Ptr.writeFault? { p with offset := p.offset + k * p.elem.bytes } h 0 = none := by
  have hp8 : p.elem.bytes = 8 := by rw [hp]; rfl
  rcases hext with ⟨a, ha, hext⟩
  have hk : k < capacity := hroom
  have hb : p.offset + k * 8 + 8 ≤ a.extent := by
    rw [hp8] at hext
    omega
  simp [Ptr.writeFault?, hp8, hw, ha, hb, Nat.zero_mul, Nat.add_zero]

/-- The count increment's `u64` addition does not overflow. -/
private theorem add?_one (m : Nat) (hm : m + 1 ≤ Ty.maxValue .u64) :
    add? (.scalar (.u64 (UInt64.ofNat m))) (.scalar (.u64 1)) =
      .ok (.scalar (.u64 (UInt64.ofNat (m + 1)))) := by
  have hm64 : m < 2 ^ 64 := by
    have h := hm
    simp only [Ty.maxValue] at h
    omega
  have hm' : m % 2 ^ 64 = m := Nat.mod_eq_of_lt hm64
  simp [add?, arithTy, EValue.toNat?, Value.ty, Ty.isUnsigned, EValue.ofNatAt, hm', hm]

private theorem shl?_u64_4 (a : Nat) (ha : a < 2 ^ 64) :
    shl? (.scalar (.u64 (UInt64.ofNat a))) (.scalar (.u64 4)) =
      .ok (.scalar (.u64 (UInt64.ofNat (a <<< 4)))) := by
  have ha' : a % 2 ^ 64 = a := Nat.mod_eq_of_lt ha
  simp [shl?, arithTy, EValue.toNat?, Value.ty, Ty.isUnsigned, ha', EValue.ofNatAt]

private theorem shl?_u64_34 (a : Nat) (ha : a < 2 ^ 64) :
    shl? (.scalar (.u64 (UInt64.ofNat a))) (.scalar (.u64 34)) =
      .ok (.scalar (.u64 (UInt64.ofNat (a <<< 34)))) := by
  have ha' : a % 2 ^ 64 = a := Nat.mod_eq_of_lt ha
  simp [shl?, arithTy, EValue.toNat?, Value.ty, Ty.isUnsigned, ha', EValue.ofNatAt]

private theorem bitOr?_u64 (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    bitOr? (.scalar (.u64 (UInt64.ofNat a))) (.scalar (.u64 (UInt64.ofNat b))) =
      .ok (.scalar (.u64 (UInt64.ofNat (a ||| b)))) := by
  have ha' : a % 2 ^ 64 = a := Nat.mod_eq_of_lt ha
  have hb' : b % 2 ^ 64 = b := Nat.mod_eq_of_lt hb
  simp [bitOr?, arithTy, EValue.toNat?, Value.ty, Ty.isUnsigned, ha', hb',
    EValue.ofNatAt]

/-- The packed-field expression of the pinned body evaluates to the packed
record word. -/
private theorem evalS_packed (env : EEnv) (h : Heap) (tag start stop : Nat)
    (htag : EEnv.lookup env 2 = some ⟨2, .scalar (.u64 (UInt64.ofNat tag)), .const⟩)
    (hstart : EEnv.lookup env 3 = some ⟨3, .scalar (.u64 (UInt64.ofNat start)), .const⟩)
    (hstop : EEnv.lookup env 4 = some ⟨4, .scalar (.u64 (UInt64.ofNat stop)), .const⟩)
    (ht : tag < 2 ^ 4) (hs : start < 2 ^ 30) (hp : stop < 2 ^ 30) :
    evalS env h
      (SExpr.bitOr ⟨113, 145⟩
        (SExpr.bitOr ⟨113, 130⟩ (SExpr.local ⟨113, 116⟩ 2 .u64)
          (SExpr.shl ⟨120, 130⟩ (SExpr.local ⟨120, 125⟩ 3 .u64)
            (SExpr.u64Lit ⟨129, 130⟩ 4)))
        (SExpr.shl ⟨135, 145⟩ (SExpr.local ⟨135, 139⟩ 4 .u64)
          (SExpr.u64Lit ⟨143, 145⟩ 34))) =
      .ok (.scalar (.u64 (UInt64.ofNat
        (Zigolean.JsonSurface.Writer.packedWord tag start stop)))) := by
  have hstart34 : start <<< 4 < 2 ^ 34 := by
    rw [Nat.shiftLeft_eq]
    calc start * 2 ^ 4 < 2 ^ 30 * 2 ^ 4 := Nat.mul_lt_mul_of_pos_right hs (by decide)
      _ = 2 ^ 34 := by rw [← Nat.pow_add]
  have hstart4 : start <<< 4 < 2 ^ 64 :=
    Nat.lt_trans hstart34 (Nat.pow_lt_pow_right (by decide) (by omega))
  have hmid34 : tag ||| (start <<< 4) < 2 ^ 34 :=
    Nat.or_lt_two_pow
      (Nat.lt_trans ht (Nat.pow_lt_pow_right (by decide) (by omega))) hstart34
  have hmid : tag ||| (start <<< 4) < 2 ^ 64 :=
    Nat.lt_trans hmid34 (Nat.pow_lt_pow_right (by decide) (by omega))
  have hstop34 : stop <<< 34 < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq]
    calc stop * 2 ^ 34 < 2 ^ 30 * 2 ^ 34 := Nat.mul_lt_mul_of_pos_right hp (by decide)
      _ = 2 ^ 64 := by rw [← Nat.pow_add]
  have htag64 : tag < 2 ^ 64 :=
    Nat.lt_trans ht (Nat.pow_lt_pow_right (by decide) (by omega))
  have hstart64 : start < 2 ^ 64 :=
    Nat.lt_trans hs (Nat.pow_lt_pow_right (by decide) (by omega))
  have hstop64 : stop < 2 ^ 64 :=
    Nat.lt_trans hp (Nat.pow_lt_pow_right (by decide) (by omega))
  have e2 : evalS env h (SExpr.local ⟨113, 116⟩ 2 .u64) =
      .ok (.scalar (.u64 (UInt64.ofNat tag))) := by
    simp only [evalS, htag]
  have e3 : evalS env h (SExpr.local ⟨120, 125⟩ 3 .u64) =
      .ok (.scalar (.u64 (UInt64.ofNat start))) := by
    simp only [evalS, hstart]
  have e4 : evalS env h (SExpr.local ⟨135, 139⟩ 4 .u64) =
      .ok (.scalar (.u64 (UInt64.ofNat stop))) := by
    simp only [evalS, hstop]
  have e5 : evalS env h (SExpr.u64Lit ⟨129, 130⟩ 4) = .ok (.scalar (.u64 4)) := rfl
  have e6 : evalS env h (SExpr.u64Lit ⟨143, 145⟩ 34) = .ok (.scalar (.u64 34)) := rfl
  have eshl3 : evalS env h
      (SExpr.shl ⟨120, 130⟩ (SExpr.local ⟨120, 125⟩ 3 .u64)
        (SExpr.u64Lit ⟨129, 130⟩ 4)) =
      .ok (.scalar (.u64 (UInt64.ofNat (start <<< 4)))) := by
    rw [show evalS env h (SExpr.shl ⟨120, 130⟩ (SExpr.local ⟨120, 125⟩ 3 .u64)
          (SExpr.u64Lit ⟨129, 130⟩ 4)) =
        lift2 shl? (evalS env h (SExpr.local ⟨120, 125⟩ 3 .u64))
          (evalS env h (SExpr.u64Lit ⟨129, 130⟩ 4)) from rfl]
    rw [e3, e5]
    exact shl?_u64_4 start hstart64
  have ebor1 : evalS env h
      (SExpr.bitOr ⟨113, 130⟩ (SExpr.local ⟨113, 116⟩ 2 .u64)
        (SExpr.shl ⟨120, 130⟩ (SExpr.local ⟨120, 125⟩ 3 .u64)
          (SExpr.u64Lit ⟨129, 130⟩ 4))) =
      .ok (.scalar (.u64 (UInt64.ofNat (tag ||| (start <<< 4))))) := by
    rw [show evalS env h (SExpr.bitOr ⟨113, 130⟩ (SExpr.local ⟨113, 116⟩ 2 .u64)
          (SExpr.shl ⟨120, 130⟩ (SExpr.local ⟨120, 125⟩ 3 .u64)
            (SExpr.u64Lit ⟨129, 130⟩ 4))) =
        lift2 bitOr? (evalS env h (SExpr.local ⟨113, 116⟩ 2 .u64))
          (evalS env h (SExpr.shl ⟨120, 130⟩ (SExpr.local ⟨120, 125⟩ 3 .u64)
            (SExpr.u64Lit ⟨129, 130⟩ 4))) from rfl]
    rw [e2, eshl3]
    exact bitOr?_u64 tag (start <<< 4) htag64 hstart4
  have eshl4 : evalS env h
      (SExpr.shl ⟨135, 145⟩ (SExpr.local ⟨135, 139⟩ 4 .u64)
        (SExpr.u64Lit ⟨143, 145⟩ 34)) =
      .ok (.scalar (.u64 (UInt64.ofNat (stop <<< 34)))) := by
    rw [show evalS env h (SExpr.shl ⟨135, 145⟩ (SExpr.local ⟨135, 139⟩ 4 .u64)
          (SExpr.u64Lit ⟨143, 145⟩ 34)) =
        lift2 shl? (evalS env h (SExpr.local ⟨135, 139⟩ 4 .u64))
          (evalS env h (SExpr.u64Lit ⟨143, 145⟩ 34)) from rfl]
    rw [e4, e6]
    exact shl?_u64_34 stop hstop64
  rw [show evalS env h
        (SExpr.bitOr ⟨113, 145⟩
          (SExpr.bitOr ⟨113, 130⟩ (SExpr.local ⟨113, 116⟩ 2 .u64)
            (SExpr.shl ⟨120, 130⟩ (SExpr.local ⟨120, 125⟩ 3 .u64)
              (SExpr.u64Lit ⟨129, 130⟩ 4)))
          (SExpr.shl ⟨135, 145⟩ (SExpr.local ⟨135, 139⟩ 4 .u64)
            (SExpr.u64Lit ⟨143, 145⟩ 34))) =
      lift2 bitOr?
        (evalS env h (SExpr.bitOr ⟨113, 130⟩ (SExpr.local ⟨113, 116⟩ 2 .u64)
          (SExpr.shl ⟨120, 130⟩ (SExpr.local ⟨120, 125⟩ 3 .u64)
            (SExpr.u64Lit ⟨129, 130⟩ 4))))
        (evalS env h (SExpr.shl ⟨135, 145⟩ (SExpr.local ⟨135, 139⟩ 4 .u64)
          (SExpr.u64Lit ⟨143, 145⟩ 34))) from rfl]
  rw [ebor1, eshl4]
  exact bitOr?_u64 (tag ||| (start <<< 4)) (stop <<< 34) hmid hstop34

/-- The `u64ToUsize` coercion of a loaded `u64` value. -/
private theorem coerce?_u64ToUsize (v : UInt64) :
    coerce? .u64ToUsize (.scalar (.u64 v)) =
      .ok (.scalar (.usize (UInt64.ofNat v.toNat))) := by
  rfl

/-! ## The pinned body's parts, as written by the resolved body -/

private abbrev p0 : SExpr := SExpr.local ⟨88, 91⟩ 0 (.manyPtr false .u64)

private abbrev i0 : SExpr := SExpr.coerce ⟨92, 109⟩ .u64ToUsize
  (SExpr.derefPtr ⟨101, 108⟩ (SExpr.local ⟨101, 106⟩ 1 (.ptr false .u64)))

private abbrev v0 : SExpr := SExpr.bitOr ⟨113, 145⟩
  (SExpr.bitOr ⟨113, 130⟩ (SExpr.local ⟨113, 116⟩ 2 .u64)
    (SExpr.shl ⟨120, 130⟩ (SExpr.local ⟨120, 125⟩ 3 .u64)
      (SExpr.u64Lit ⟨129, 130⟩ 4)))
  (SExpr.shl ⟨135, 145⟩ (SExpr.local ⟨135, 139⟩ 4 .u64)
    (SExpr.u64Lit ⟨143, 145⟩ 34))

private abbrev q0 : SExpr := SExpr.local ⟨152, 157⟩ 1 (.ptr false .u64)

private abbrev w0 : SExpr := SExpr.add ⟨152, 165⟩
  (SExpr.derefPtr ⟨152, 165⟩ (SExpr.local ⟨152, 157⟩ 1 (.ptr false .u64)))
  (SExpr.u64Lit ⟨163, 164⟩ 1)

private abbrev a1 : SStmt := SStmt.ptrStore ⟨88, 147⟩ p0 i0 v0

private abbrev b1 : SStmt := SStmt.seq ⟨152, 167⟩
  (SStmt.derefStore ⟨152, 165⟩ q0 w0) (SStmt.skip ⟨82, 167⟩)

private abbrev inner : SStmt := SStmt.seq ⟨88, 167⟩ a1 b1

/-- Every state satisfying the writer's precondition runs the pinned body to a
normal void completion with the writer's effects. -/
theorem pushRec_correct
    (env : EEnv) (h : Heap) (rec cnt : PtrDesc)
    (tag start stop k capacity : Nat) (ws : List Nat)
    (hpre : PushRecPre env h rec cnt tag start stop k capacity ws) :
    ∃ (n : Nat) (h' : Heap),
      SSteps n (SConfig.initial env h pushRecBody) ⟨env, h', .done, []⟩ ∧
      PushRecPost h h' rec cnt tag start stop k ws := by
  let pw : Nat := Zigolean.JsonSurface.Writer.packedWord tag start stop
  let recK : PtrDesc := { rec with offset := rec.offset + k * rec.elem.bytes }
  let h₁ : Heap := storeBytes h recK 0 pw
  let h₂ : Heap := storeBytes h₁ cnt 0 (k + 1)
  have hpw_lt : pw < 2 ^ 64 :=
    packedWord_lt_two_pow_64 tag start stop hpre.tagFits hpre.startFits hpre.stopFits
  have hinc : k + 1 < 2 ^ 64 := by
    have h := hpre.incrementDefined
    simp only [Ty.maxValue] at h
    omega
  have hrec8 : rec.elem.bytes = 8 := by rw [hpre.recElem]; rfl
  have hcnt8 : cnt.elem.bytes = 8 := by rw [hpre.cntElem]; rfl
  have hslot_wf : Ptr.writeFault? recK h 0 = none :=
    writeFault?_shift_none h rec k capacity hpre.recElem hpre.recWritable
      hpre.roomBound hpre.tapeExtent
  have hwf₁ : Ptr.writeFault? cnt h₁ 0 = none := by
    rw [writeFault?_storeBytes h cnt recK 0 pw]
    exact hpre.countWritable
  have hcnt_read : Ptr.read? cnt h₁ 0 = .ok k := by
    have hbridge : storeBytes h recK 0 pw = storeBytes h rec k pw := by
      show Ptr.storeLoop h rec.alloc
          (rec.offset + k * rec.elem.bytes + 0 * rec.elem.bytes) pw rec.elem.bytes 0 =
        Ptr.storeLoop h rec.alloc (rec.offset + k * rec.elem.bytes) pw rec.elem.bytes 0
      simp only [Nat.zero_mul, Nat.add_zero]
    rw [show h₁ = storeBytes h rec k pw from hbridge]
    rw [read?_storeBytes_disjoint h cnt rec k 0 pw hpre.cntElem hpre.recElem
      hpre.slotDisjointCount]
    exact hpre.countValue
  unfold pushRecBody
  have heval_p : evalS env h p0 = .ok (.ptr rec) := by
    simp only [evalS, hpre.recVal]
  have heval_i : evalS env h i0 =
      .ok (.scalar (.usize (UInt64.ofNat k))) := by
    simp only [evalS, lift1, loadPtr?, hpre.cntVal, hpre.countValue, hpre.cntElem,
      EValue.ofNatAt, coerce?_u64ToUsize, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt hpre.castDefined] <;> rfl
  have heval_v : evalS env h v0 = .ok (.scalar (.u64 (UInt64.ofNat pw))) :=
    evalS_packed env h tag start stop hpre.tagVal hpre.startVal hpre.stopVal
      hpre.tagFits hpre.startFits hpre.stopFits
  have haddPtr : addPtr? (.ptr rec) (.scalar (.usize (UInt64.ofNat k))) =
      .ok (.ptr recK) := by
    have hk' : (UInt64.ofNat k).toNat = k := by
      rw [UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt hpre.castDefined
    show (if rec.many then
        (match EValue.toNat? (.scalar (.usize (UInt64.ofNat k))) with
         | some i => Except.ok (EValue.ptr { rec with offset := rec.offset + i * rec.elem.bytes })
         | none => Except.error Zigolean.Semantics.Exec.Fault.typeMismatch)
      else Except.error Zigolean.Semantics.Exec.Fault.typeMismatch) =
      Except.ok (EValue.ptr recK)
    rw [if_pos hpre.recMany]
    rw [show EValue.toNat? (.scalar (.usize (UInt64.ofNat k))) =
          some (UInt64.ofNat k).toNat from rfl, hk']
  have hstore : storePtr? recK (.scalar (.u64 (UInt64.ofNat pw))) h =
      .ok (storeBytes h recK 0 pw) := by
    simp [storePtr?, EValue.toNat?, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt hpw_lt, Ptr.write?, hslot_wf, storeBytes]
  have hstep3_eq : stepPtrStoreS env h [.seq b1, .block] ⟨88, 147⟩ p0 i0 v0 =
      ⟨env, h₁, .run b1, [.block]⟩ := by
    simp only [stepPtrStoreS, heval_p, heval_i, heval_v, haddPtr, hstore,
      finishS] <;> rfl
  have heval_q : evalS env h₁ q0 = .ok (.ptr cnt) := by
    simp only [evalS, hpre.cntVal]
  have hderef : evalS env h₁ (SExpr.derefPtr ⟨152, 165⟩ q0) =
      .ok (.scalar (.u64 (UInt64.ofNat k))) := by
    simp only [evalS, loadPtr?, hpre.cntVal, hcnt_read, hpre.cntElem,
      EValue.ofNatAt]
  have heval_w : evalS env h₁ w0 =
      .ok (.scalar (.u64 (UInt64.ofNat (k + 1)))) := by
    show evalS env h₁ (SExpr.add ⟨152, 165⟩ (SExpr.derefPtr ⟨152, 165⟩ q0)
        (SExpr.u64Lit ⟨163, 164⟩ 1)) =
      .ok (.scalar (.u64 (UInt64.ofNat (k + 1))))
    rw [show evalS env h₁ (SExpr.add ⟨152, 165⟩ (SExpr.derefPtr ⟨152, 165⟩ q0)
            (SExpr.u64Lit ⟨163, 164⟩ 1)) =
          lift2 add? (evalS env h₁ (SExpr.derefPtr ⟨152, 165⟩ q0))
            (evalS env h₁ (SExpr.u64Lit ⟨163, 164⟩ 1)) from rfl]
    rw [hderef]
    rw [show evalS env h₁ (SExpr.u64Lit ⟨163, 164⟩ 1) =
          .ok (.scalar (.u64 1)) from rfl]
    rw [show lift2 add? (.ok (.scalar (.u64 (UInt64.ofNat k))))
            (.ok (.scalar (.u64 1))) =
          add? (.scalar (.u64 (UInt64.ofNat k))) (.scalar (.u64 1)) from rfl]
    exact add?_one k hpre.incrementDefined
  have hstore2 : storePtr? cnt (.scalar (.u64 (UInt64.ofNat (k + 1)))) h₁ =
      .ok (storeBytes h₁ cnt 0 (k + 1)) := by
    simp [storePtr?, EValue.toNat?, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt hinc, Ptr.write?, hwf₁, storeBytes]
  have hstep5_eq : stepDerefStoreS env h₁ [.seq (SStmt.skip ⟨82, 167⟩), .block]
      ⟨152, 165⟩ q0 w0 =
      ⟨env, h₂, .run (SStmt.skip ⟨82, 167⟩), [.block]⟩ := by
    simp only [stepDerefStoreS, heval_q, heval_w, hstore2, finishS] <;> rfl
  have hpost : PushRecPost h h₂ rec cnt tag start stop k ws := by
    refine ⟨?_, ?_, ?_⟩
    · exact read?_storeBytes_self h₁ cnt 0 (k + 1) hpre.cntElem hinc hwf₁
    · intro i hi
      have hlen : (ws ++ [pw]).length = k + 1 := by
        rw [List.length_append, List.length_singleton, hpre.prefixLen]
      have hik : i < k + 1 := by rw [← hlen]; exact hi
      show Ptr.read? rec (storeBytes h₁ cnt 0 (k + 1)) i =
        .ok ((ws ++ [pw]).getD i 0)
      by_cases hlt : i < k
      · have hd : ElemDisjoint cnt 0 rec i := by
          rcases hpre.prefixDisjointCount with h | h | h
          · exact Or.inl (fun hc => h hc.symm)
          · refine Or.inr (Or.inl ?_)
            rw [hcnt8] at h
            rw [hrec8, hcnt8] at ⊢
            simp only [Nat.zero_mul, Nat.add_zero] at h ⊢
            omega
          · refine Or.inr (Or.inr ?_)
            rw [hrec8] at h
            rw [hrec8, hcnt8] at ⊢
            simp only [Nat.zero_mul, Nat.add_zero] at h ⊢
            omega
        rw [read?_storeBytes_disjoint h₁ rec cnt 0 i (k + 1) hpre.recElem hpre.cntElem hd]
        rw [show h₁ = storeBytes h { rec with offset := rec.offset + k * rec.elem.bytes } 0 pw
            from rfl]
        rw [read?_storeBytes_shift_ne h rec k i pw hpre.recElem (by omega)]
        rw [hpre.«prefix» i (by rw [hpre.prefixLen]; exact hlt)]
        rw [getD_append_left ws [pw] i 0 (by rw [hpre.prefixLen]; exact hlt)]
      · have hik' : i = k := by omega
        subst i
        have hd : ElemDisjoint cnt 0 rec k := by
          rcases hpre.slotDisjointCount with h | h | h
          · exact Or.inl (fun hc => h hc.symm)
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl h)
        rw [read?_storeBytes_disjoint h₁ rec cnt 0 k (k + 1) hpre.recElem hpre.cntElem hd]
        rw [show h₁ = storeBytes h { rec with offset := rec.offset + k * rec.elem.bytes } 0 pw
            from rfl]
        have hself : Ptr.read? rec
            (storeBytes h { rec with offset := rec.offset + k * rec.elem.bytes } 0 pw) k =
            .ok pw := by
          have hsr := read?_storeBytes_self h recK 0 pw hpre.recElem hpw_lt hslot_wf
          have hshift : Ptr.read? recK (storeBytes h recK 0 pw) 0 =
              Ptr.read? rec (storeBytes h recK 0 pw) k :=
            read?_shift rec (storeBytes h recK 0 pw) k
          rw [hshift] at hsr
          exact hsr
        rw [hself, ← hpre.prefixLen, getD_append_self]
    · refine ⟨?_, ?_⟩
      · intro id off hnot
        show (storeBytes h₁ cnt 0 (k + 1)).byte? id off = h.byte? id off
        rw [storeBytes_byte?_frame h₁ cnt 0 (k + 1) (fun hw => hnot (Or.inr hw))]
        show (storeBytes h recK 0 pw).byte? id off = h.byte? id off
        rw [storeBytes_byte?_frame h recK 0 pw (by
          intro hw
          have hw' : InElem { rec with offset := rec.offset + k * rec.elem.bytes } 0
              id off := hw
          exact hnot (Or.inl (by simpa [InElem, Nat.zero_mul] using hw')))]
      · intro id off hnot
        show (storeBytes h₁ cnt 0 (k + 1)).initialized id off = h.initialized id off
        rw [storeBytes_initialized_frame h₁ cnt 0 (k + 1) (fun hw => hnot (Or.inr hw))]
        show (storeBytes h recK 0 pw).initialized id off = h.initialized id off
        rw [storeBytes_initialized_frame h recK 0 pw (by
          intro hw
          have hw' : InElem { rec with offset := rec.offset + k * rec.elem.bytes } 0
              id off := hw
          exact hnot (Or.inl (by simpa [InElem, Nat.zero_mul] using hw')))]
  have hstep1 : SStep ⟨env, h, .run (SStmt.block ⟨82, 167⟩ inner), []⟩
      ⟨env, h, .run inner, [.block]⟩ := SStep.block env h [] ⟨82, 167⟩ inner
  have hstep2 : SStep ⟨env, h, .run inner, [.block]⟩
      ⟨env, h, .run a1, [.seq b1, .block]⟩ :=
    SStep.seq env h [.block] ⟨88, 167⟩ a1 b1
  have hstep3 : SStep ⟨env, h, .run a1, [.seq b1, .block]⟩
      ⟨env, h₁, .run b1, [.block]⟩ := by
    have hh := SStep.ptrStore env h [.seq b1, .block] ⟨88, 147⟩ p0 i0 v0
    rw [hstep3_eq] at hh
    exact hh
  have hstep4 : SStep ⟨env, h₁, .run b1, [.block]⟩
      ⟨env, h₁, .run (SStmt.derefStore ⟨152, 165⟩ q0 w0),
        [.seq (SStmt.skip ⟨82, 167⟩), .block]⟩ :=
    SStep.seq env h₁ [.block] ⟨152, 167⟩ (SStmt.derefStore ⟨152, 165⟩ q0 w0)
      (SStmt.skip ⟨82, 167⟩)
  have hstep5 : SStep ⟨env, h₁, .run (SStmt.derefStore ⟨152, 165⟩ q0 w0),
        [.seq (SStmt.skip ⟨82, 167⟩), .block]⟩
      ⟨env, h₂, .run (SStmt.skip ⟨82, 167⟩), [.block]⟩ := by
    have hh := SStep.derefStore env h₁ [.seq (SStmt.skip ⟨82, 167⟩), .block]
      ⟨152, 165⟩ q0 w0
    rw [hstep5_eq] at hh
    exact hh
  have hstep6 : SStep ⟨env, h₂, .run (SStmt.skip ⟨82, 167⟩), [.block]⟩
      ⟨env, h₂, .done, []⟩ := SStep.skip env h₂ [.block] ⟨82, 167⟩
  refine ⟨6, h₂, ?_, hpost⟩
  exact SSteps.succ (n := 5) hstep1
    (SSteps.succ (n := 4) hstep2
      (SSteps.succ (n := 3) hstep3
        (SSteps.succ (n := 2) hstep4
          (SSteps.succ (n := 1) hstep5
            (SSteps.succ (n := 0) hstep6 (SSteps.zero _))))))

/-- The same run on the extended core machine, at the translated entry body. -/
theorem pushRec_correct_core
    (env : EEnv) (h : Heap) (rec cnt : PtrDesc)
    (tag start stop k capacity : Nat) (ws : List Nat)
    (hpre : PushRecPre env h rec cnt tag start stop k capacity ws) :
    ∃ (n : Nat) (h' : Heap),
      ESteps n (EConfig.initial env h (toEStmt pushRecBody))
        ⟨env, h', .done, []⟩ ∧
      PushRecPost h h' rec cnt tag start stop k ws := by
  obtain ⟨n, h', hsteps, hpost⟩ :=
    pushRec_correct env h rec cnt tag start stop k capacity ws hpre
  refine ⟨n, h', ?_, hpost⟩
  have hs := ssteps_simulates hsteps
  rw [show toEConfig (SConfig.initial env h pushRecBody) =
        EConfig.initial env h (toEStmt pushRecBody) from rfl,
      show toEConfig (⟨env, h', SCtrl.done, []⟩ : SConfig) =
        (⟨env, h', ECtrl.done, []⟩ : EConfig) from rfl] at hs
  exact hs

/-- Total correctness of the function the pinned source denotes: the source
denotes `pushRecBody` as the void `pushRec` entry, and every state satisfying
the writer's precondition runs that entry body to a normal void completion with
the writer's effects. -/
theorem pushRec_total_correct
    (env : EEnv) (h : Heap) (rec cnt : PtrDesc)
    (tag start stop k capacity : Nat) (ws : List Nat)
    (hpre : PushRecPre env h rec cnt tag start stop k capacity ws) :
    ∃ (d : Denotation) (n : Nat) (h' : Heap),
      denote pushRecModule = .ok d ∧
      d.surface = some pushRecBody ∧
      entryShape? d =
        some ⟨"pushRec", none,
          [(0, .manyPtr false .u64), (1, .ptr false .u64),
           (2, .u64), (3, .u64), (4, .u64)]⟩ ∧
      Option.map EFunc.body d.entry = some (toEStmt pushRecBody) ∧
      ESteps n (EConfig.initial env h (toEStmt pushRecBody))
        ⟨env, h', .done, []⟩ ∧
      PushRecPost h h' rec cnt tag start stop k ws := by
  obtain ⟨hden, hsurf, hentry, hbody⟩ := pushRec_module_denotes
  obtain ⟨n, h', hsteps, hpost⟩ :=
    pushRec_correct_core env h rec cnt tag start stop k capacity ws hpre
  exact ⟨pushRecDenotation, n, h', hden, hsurf, hentry, hbody, hsteps, hpost⟩

/-- The open-object fixture satisfies the precondition. -/
theorem pushRecPre_witness :
    PushRecPre writerLocals writerHeap writerRecDesc writerCountDesc
      2 10 11 1 4 [0] := by
  refine
    { recVal := rfl
      cntVal := rfl
      tagVal := rfl
      startVal := rfl
      stopVal := rfl
      recElem := rfl
      recMany := rfl
      recWritable := rfl
      cntElem := rfl
      cntSingle := rfl
      cntWritable := rfl
      recAligned := by decide
      cntAligned := by decide
      countValue := rfl
      countWritable := rfl
      roomBound := Zigolean.JsonSurface.Writer.room_fixture
      tapeExtent := ⟨Zigolean.JsonSurface.Writer.writerTape, by rfl, by decide⟩
      «prefix» := by
        intro i hi
        have hi' : i < 1 := hi
        have hi0 : i = 0 := by omega
        subst i
        rfl
      prefixLen := rfl
      slotDisjointCount := by unfold ElemDisjoint; left; decide
      prefixDisjointCount := by unfold PrefixDisjoint; left; decide
      castDefined := by decide
      incrementDefined := by decide
      tagFits := by decide
      startFits := by decide
      stopFits := by decide }

#print axioms pushRecPre_witness
#print axioms pushRec_module_denotes
#print axioms pushRec_correct
#print axioms pushRec_correct_core
#print axioms pushRec_total_correct

end Zigolean.Writer
