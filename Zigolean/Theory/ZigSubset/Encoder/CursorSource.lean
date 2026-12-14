/-
The shipped encoder's `Cursor` writers (`python/src/zigolean_dumps.zig:542-633`)
over M1, against the buffer vocabulary of `Encoder.Externs`.

The cursor is bookkeeping over the buffer's inline/heap byte span plus the bytes
written past its recorded length and not yet synced.  The source keeps raw
byte pointers `p`/`end`; because no writer in this slice moves the base between
refills, the pair becomes the logical `used`/`cap` pair and `p == end` is
`used = cap` (`cursor_room_zero_iff`).  `refill` consumes the growth contract
`BufferEnsureFullTarget` rather than the growth implementation, which is what
lets the cursor be proved before `BufferSource`.

Pinned slices (whole file `python/src/zigolean_dumps.zig`, sha256
`113ba1698843616d5ba54f739a83f26ca2895cd036c8a448fcd90a2ed9fee4b4`):
`refill` `:569-574` (`68eb5e7b…ef67`), `putByte` `:576-580` (`a1f55e3c…80c5`),
`appendBytes` `:597-602` (`21a6f1bd…7f92`).

Facts the committed growth postcondition does not state are named rather than
assumed, in `EnsureFrame`: the memory stays well formed, the new heap span is a
writable byte view, the capacity stays inside the word, and an admitted growth
request never silently refuses.  `BufferHeapWritable` is the cursor's own
byte-view fact.  The address-space side of an ensure request is an explicit
hypothesis of each caller (`c.used + want < 2 ^ 64`), because the committed
postcondition does not bound the capacity.  All are hypotheses, never axioms.
-/
import Zigolean.Theory.ZigSubset.Encoder.Externs

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zigolean.Theory.ZigSubset.Encoder

open Zigolean.Python.Dumps
open Zigolean.Theory.ZigSubset.MemoryModel

/-! ## Pinned cursor source slices -/

/-- Exact text of `Cursor.refill` (`python/src/zigolean_dumps.zig:569-574`),
sha256 `68eb5e7b…ef67`. -/
def refillSourceText : String :=
  "    pub fn refill(self: *Cursor, want: usize) EncodeError!void {\n" ++
  "        self.sync();\n" ++
  "        if (self.buf.cap - self.buf.len < want) try self.buf.ensure(want);\n" ++
  "        self.p = self.buf.base() + self.buf.len;\n" ++
  "        self.end = self.buf.base() + self.buf.cap;\n" ++
  "    }\n"

def refillSha256 : String :=
  "68eb5e7bd84c73c72fd1d532498b0f16417c2c2ddc80c8ad631f386ed751ef67"

/-- Exact text of `Cursor.putByte` (`:576-580`), sha256 `a1f55e3c…80c5`. -/
def putByteSourceText : String :=
  "    pub inline fn putByte(self: *Cursor, b: u8) EncodeError!void {\n" ++
  "        if (self.p == self.end) try self.refill(16);\n" ++
  "        self.p[0] = b;\n" ++
  "        self.p += 1;\n" ++
  "    }\n"

def putByteSha256 : String :=
  "a1f55e3c3b65bf2f64c915c99cb9123d41a3316bbbf93fa756177240aa8e80c5"

/-- Exact text of `Cursor.appendBytes` (`:597-602`), sha256 `21a6f1bd…7f92`. -/
def appendBytesSourceText : String :=
  "    pub fn appendBytes(self: *Cursor, s: []const u8) EncodeError!void {\n" ++
  "        if (s.len == 0) return;\n" ++
  "        if (s.len > self.room()) try self.refill(s.len);\n" ++
  "        copyBytes(self.p, s);\n" ++
  "        self.p += s.len;\n" ++
  "    }\n"

def appendBytesSha256 : String :=
  "21a6f1bd107e57203babd897fce479558ab65ea8ab25263e391a9d1ef32a7f92"

/-! ## Two facts of the heap span -/

/-- The buffer's heap span, when present, is a byte view a writer may store
through: width one (so element `k` is byte `offset + k`) and not const. -/
def BufferHeapWritable (b : BufferState) : Prop :=
  ∀ p, b.heap = some p → p.width = 1 ∧ p.isConst = false

/-- `BufferHeapWritable` supplies the byte-view hypothesis of the write
helpers. -/
theorem bufferHeapWidth_of_writable {b : BufferState} (h : BufferHeapWritable b) :
    BufferHeapWidth b :=
  fun p hp => (h p hp).1

/-- The facts a growth step must keep that the committed growth postcondition
does not state: the resulting memory is well formed, the heap span stays a
writable byte view, the capacity stays inside the word, and the operation never
silently refuses an admitted request. -/
structure EnsureFrame (ensure : Mem → BufferState → Nat → Option (Mem × BufferState)) : Prop where
  wf : ∀ m b extra m' b', m.WF → BufferWellFormed m b → b.len + extra < 2 ^ 64 →
    ensure m b extra = some (m', b') → m'.WF
  writable : ∀ m b extra m' b', m.WF → BufferWellFormed m b → b.len + extra < 2 ^ 64 →
    BufferHeapWritable b → ensure m b extra = some (m', b') → BufferHeapWritable b'
  capBound : ∀ m b extra m' b', m.WF → BufferWellFormed m b → b.len + extra < 2 ^ 64 →
    ensure m b extra = some (m', b') → b'.cap < 2 ^ 64
  total : ∀ m b extra, m.WF → BufferWellFormed m b → b.len + extra < 2 ^ 64 →
    ∃ r, ensure m b extra = some r

/-- A capacity-clamping step inhabits `EnsureFrame`: it never refuses, leaves the
memory and the heap span alone, and records a capacity inside the word.  The
identity step cannot inhabit it, because `capBound` would then demand
`b.cap < 2 ^ 64` of an arbitrary buffer's capacity. -/
def ensureClamp (m : Mem) (b : BufferState) (_extra : Nat) : Option (Mem × BufferState) :=
  some (m, { b with cap := Nat.min b.cap 1024 })

theorem witness_ensureFrame : EnsureFrame ensureClamp where
  wf := by
    intro m b extra m' b' hwf hb hne h
    simp only [ensureClamp, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact hwf
  writable := by
    intro m b extra m' b' hwf hb hne hbw h
    simp only [ensureClamp, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hbw
  capBound := by
    intro m b extra m' b' hwf hb hne h
    simp only [ensureClamp, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only
    have hle : Nat.min b.cap 1024 ≤ 1024 := Nat.min_le_right _ _
    omega
  total := by
    intro m b extra hwf hb hne
    exact ⟨(m, { b with cap := Nat.min b.cap 1024 }), rfl⟩

/-! ## Buffer byte plumbing -/

@[simp] theorem bufferByte_update_len (m : Mem) (b : BufferState) (l k : Nat) :
    BufferByte m { b with len := l } k = BufferByte m b k := by
  cases b
  rfl

@[simp] theorem bufferInit_update_len (m : Mem) (b : BufferState) (l k : Nat) :
    BufferInit m { b with len := l } k = BufferInit m b k := by
  cases b
  rfl

theorem bufferWellFormed_sync {m : Mem} {b : BufferState} {u : Nat}
    (hb : BufferWellFormed m b) (hu : u ≤ b.cap)
    (hinit : ∀ k, k < u → BufferInit m b k) :
    BufferWellFormed m { b with len := u } where
  lenLeCap := hu
  inlineCap := hb.inlineCap
  heapLive := hb.heapLive
  heapOffset := hb.heapOffset
  heapExtent := hb.heapExtent
  heapPrefixInitialized := by
    intro p c hp hc hgen k hk
    have hp' : b.heap = some p := by simpa using hp
    have hbi : BufferInit m b k := hinit k hk
    simp only [BufferInit, hp'] at hbi
    obtain ⟨c', hc', _, hinit'⟩ := hbi
    have hcc : c' = c := Option.some.inj (hc'.symm.trans hc)
    rw [hcc] at hinit'
    exact hinit'

/-! ## List plumbing for the cursor contents -/

theorem getD_append_left {a b : List UInt8} {k : Nat} (hk : k < a.length) :
    (a ++ b).getD k 0 = a.getD k 0 := by
  induction a generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
      cases k with
      | zero => rfl
      | succ k => simpa using ih (by simpa using hk)

theorem getD_append_right {a b : List UInt8} {k : Nat} :
    (a ++ b).getD (a.length + k) 0 = b.getD k 0 := by
  induction a generalizing k with
  | nil => simp
  | cons x xs ih =>
      have hlen : (x :: xs).length + k = xs.length + k + 1 := by
        simp only [List.length_cons]
        omega
      rw [hlen]
      simp only [List.cons_append, List.getD_cons_succ]
      exact ih

/-! ## Writing through the buffer heap span -/

private theorem writeBytes_point_other {c : Cell} {base v n j : Nat}
    (hj : ¬ (j < base + n ∧ base ≤ j)) :
    (c.writeBytes base v n).bytes j = c.bytes j ∧
      ((c.writeBytes base v n).init j = c.init j) := by
  simp [Cell.writeBytes, hj]

/-- A single buffer byte write at index `k` leaves the byte and initialization
entry at every other index alone, and leaves the recorded heap span alone. -/
theorem setByte_frame {m : Mem} {b : BufferState} {k j : Nat} {x : UInt8}
    {m' : Mem} {b' : BufferState}
    (hbw : BufferHeapWidth b) (h : setByte m b k x = some (m', b')) (hj : j ≠ k) :
    b'.heap = b.heap ∧
      (BufferByte m' b' j = BufferByte m b j ∧
        (BufferInit m b j → BufferInit m' b' j)) := by
  cases hb : b.heap with
  | none =>
      simp only [setByte, hb] at h
      cases h
      refine ⟨?_, ?_, ?_⟩
      · simp [hb]
      · by_cases hjk : j = k
        · exact absurd hjk hj
        · simp [BufferByte, hb, hjk]
      · intro hbi
        simpa [BufferInit, hb] using hbi
  | some p =>
      simp only [setByte, hb] at h
      cases hs : p.store? m k x.toNat with
      | error e =>
          simp only [hs] at h
          cases h
      | ok m2 =>
          simp only [hs] at h
          have hpair : (m2, b) = (m', b') := Option.some.inj h
          have hm' : m' = m2 := (Prod.mk.inj hpair).1.symm
          have hb' : b' = b := (Prod.mk.inj hpair).2.symm
          subst hm'
          obtain ⟨c, hc, hconst, hgen, hbnd, hm2⟩ := Ptr.store?_ok_shape hs
          have hwid : p.width = 1 := hbw p hb
          subst hm2
          have hcell : (m.setCell p.prov.id (c.writeBytes (p.offset + k * p.width) x.toNat p.width)).cells
              p.prov.id = some (c.writeBytes (p.offset + k * p.width) x.toNat p.width) := by
            simp [Mem.setCell]
          have hnot : ¬ (p.offset + j < p.offset + k * p.width + p.width ∧
              p.offset + k * p.width ≤ p.offset + j) := by
            rw [hwid]; omega
          obtain ⟨hbts, hinit⟩ := writeBytes_point_other
            (c := c) (base := p.offset + k * p.width) (v := x.toNat) (n := p.width)
            (j := p.offset + j) hnot
          have hgen' : (c.writeBytes (p.offset + k * p.width) x.toNat p.width).gen = c.gen :=
            Cell.writeBytes_gen c _ _ _
          refine ⟨?_, ?_, ?_⟩
          · rw [hb']; exact hb
          · simp only [BufferByte, hb', hb, hc, hcell, hgen', hgen, hbts]
          · intro hbi
            simp only [BufferInit, hb] at hbi
            obtain ⟨c', hc', hgen'', hinit'⟩ := hbi
            have hcc : c' = c := Option.some.inj (hc'.symm.trans hc)
            rw [hcc] at hgen'' hinit'
            rw [hb']
            unfold BufferInit
            rw [hb]
            exact ⟨c.writeBytes (p.offset + k * p.width) x.toNat p.width, hcell,
              by rw [hgen']; exact hgen'', by rw [hinit]; exact hinit'⟩

/-- The multi-byte write leaves the initialization entry at every index outside
the written range initialized. -/
theorem setBytes_init_frame {m : Mem} {b : BufferState} {k : Nat} {bs : List UInt8}
    {m' : Mem} {b' : BufferState} (hbw : BufferHeapWidth b)
    (h : setBytes m b k bs = some (m', b'))
    {j : Nat} (hj : ∀ i, i < bs.length → j ≠ k + i) :
    BufferInit m b j → BufferInit m' b' j := by
  induction bs generalizing m b k with
  | nil =>
      cases h
      exact id
  | cons x xs ih =>
      cases hs : setByte m b k x with
      | none =>
          have h1 : setBytes m b k (x :: xs) = none := by
            simp [setBytes, setBytesFrom, hs]
          rw [h1] at h
          cases h
      | some r =>
          obtain ⟨m1, b1⟩ := r
          have h1 : setBytes m b k (x :: xs) = setBytes m1 b1 (k + 1) xs := by
            simp [setBytes, setBytesFrom, hs]
          rw [h1] at h
          have hstep : b1.heap = b.heap ∧
              BufferByte m1 b1 j = BufferByte m b j ∧
              (BufferInit m b j → BufferInit m1 b1 j) :=
            setByte_frame hbw hs (by
              intro he
              exact hj 0 (by simp) (by simpa using he))
          have hbw1 : BufferHeapWidth b1 := by
            intro p hp
            exact hbw p (by rw [← hstep.1]; exact hp)
          intro hbi
          exact ih hbw1 h (by
            intro i hi he
            exact hj (i + 1) (by simp [hi]) (by omega)) (hstep.2.2 hbi)

/-! ## Cursor state -/

/-- `self.buf.len = ptr(self.p) - ptr(base)`. -/
def syncM (m : Mem) (c : CursorState) : Mem × CursorState :=
  (m, { buf := { c.buf with len := c.used }, pending := 0 })

@[simp] theorem syncM_buf (m : Mem) (c : CursorState) :
    (syncM m c).2.buf = { c.buf with len := c.used } := rfl

@[simp] theorem syncM_pending (m : Mem) (c : CursorState) :
    (syncM m c).2.pending = 0 := rfl

@[simp] theorem syncM_used (m : Mem) (c : CursorState) :
    (syncM m c).2.used = c.used := by
  simp [CursorState.used, syncM]

/-- `CursorBytes` is insensitive to how the pending count is split, as long as
the logical head is the same. -/
theorem cursorBytes_congr {m : Mem} {c c' : CursorState} {bs : List UInt8}
    (h : CursorBytes m c bs) (hb : c'.buf = c.buf) (hu : c'.used = c.used) :
    CursorBytes m c' bs := by
  refine ⟨?_, ?_⟩
  · rw [h.1, hu]
  · intro k hk
    rw [hu] at hk
    rw [hb]
    exact h.2 k hk

/-- Cursor well-formedness is insensitive to how the pending count is split. -/
theorem cursorWellFormed_congr {m : Mem} {c c' : CursorState}
    (h : CursorWellFormed m c) (hb : c'.buf = c.buf) (hu : c'.used = c.used) :
    CursorWellFormed m c' where
  buffer := by rw [hb]; exact h.buffer
  fits := by rw [hu, hb]; exact h.fits

/-- Appending `s` at the cursor's write head gives the cursor holding
`bs ++ s`. -/
theorem cursorBytes_append {m m' : Mem} {c : CursorState} {b' : BufferState}
    {bs s : List UInt8}
    (hbytes : CursorBytes m c bs)
    (huse : c.used ≤ c.buf.cap)
    (hlen : b'.len = c.buf.len)
    (hcap : b'.cap = c.buf.cap)
    (hbyte : ∀ i, i < s.length → BufferByte m' b' (c.used + i) = s.getD i 0 ∧
      BufferInit m' b' (c.used + i))
    (houtB : ∀ j, j < c.buf.cap → (∀ i, i < s.length → j ≠ c.used + i) →
      BufferByte m' b' j = BufferByte m c.buf j)
    (houtI : ∀ j, j < c.buf.cap → (∀ i, i < s.length → j ≠ c.used + i) →
      (BufferInit m c.buf j → BufferInit m' b' j)) :
    CursorBytes m' { buf := b', pending := c.pending + s.length } (bs ++ s) := by
  have hused : bs.length = c.buf.len + c.pending := hbytes.1
  refine ⟨?_, ?_⟩
  · simp only [CursorState.used, List.length_append]
    omega
  · intro k hk
    simp only [CursorState.used] at hk
    rcases Nat.lt_or_ge k c.used with hlt | hge
    · have hcapk : k < c.buf.cap := by omega
      have hout : ∀ i, i < s.length → k ≠ c.used + i := by omega
      refine ⟨?_, ?_⟩
      · rw [houtB k hcapk hout, (hbytes.2 k hlt).1]
        exact (getD_append_left (by rw [hbytes.1]; exact hlt)).symm
      · exact houtI k hcapk hout (hbytes.2 k hlt).2
    · obtain ⟨i, hi⟩ : ∃ i, k = c.used + i := ⟨k - c.used, by omega⟩
      subst hi
      have hi' : i < s.length := by
        simp only [CursorState.used] at hk
        omega
      refine ⟨?_, ?_⟩
      · rw [hbyte i hi' |>.1, ← hbytes.1]
        exact (getD_append_right (a := bs) (b := s) (k := i)).symm
      · exact (hbyte i hi').2

/-- The room a cursor has bounds every write index of a reservation. -/
theorem used_add_lt_cap {c : CursorState} (hfit : c.used ≤ c.buf.cap) {n i : Nat}
    (hn : n ≤ c.room) (hi : i < n) : c.used + i < c.buf.cap := by
  simp only [CursorState.room] at hn
  omega

theorem sync_spec {m : Mem} {c : CursorState} {bs : List UInt8}
    (h : CursorBytes m c bs) :
    BufferBytes m (syncM m c).2.buf bs ∧ (syncM m c).2.pending = 0 := by
  refine ⟨⟨?_, ?_⟩, rfl⟩
  · show (syncM m c).2.buf.len = bs.length
    rw [show (syncM m c).2.buf.len = c.used from rfl]
    exact h.1.symm
  · intro k hk
    simp only [syncM] at hk ⊢
    exact h.2 k hk

/-! ## `reacquire` -/

/-- `self.p = buf.base() + buf.len`, i.e. the head the recorded length names. -/
def reacquireM (c : CursorState) : CursorState :=
  { buf := c.buf, pending := 0 }

theorem reacquire_spec {m : Mem} {c : CursorState} {bs : List UInt8}
    (hb : BufferWellFormed m c.buf) (hp : c.pending = 0) (h : CursorBytes m c bs) :
    CursorWellFormed m (reacquireM c) ∧ CursorBytes m (reacquireM c) bs := by
  refine ⟨⟨hb, ?_⟩, ?_, ?_⟩
  · simp only [reacquireM, CursorState.used]
    exact hb.lenLeCap
  · simpa [reacquireM, CursorState.used, hp] using h.1
  · intro k hk
    simp only [reacquireM, CursorState.used] at hk ⊢
    exact h.2 k (by simpa [CursorState.used, hp] using hk)

/-! ## The `p == end` test -/

theorem cursor_room_zero_iff {c : CursorState} (h : c.used ≤ c.buf.cap) :
    c.room = 0 ↔ c.used = c.buf.cap := by
  simp only [CursorState.room]
  omega

/-! ## `refill` -/

/-- `sync; if (cap - len < want) ensure(want); p = base + len; end = base + cap`. -/
def refillM (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (m : Mem) (c : CursorState) (want : Nat) : Option (Mem × CursorState) :=
  if (syncM m c).2.buf.cap - (syncM m c).2.buf.len < want then
    (ensure m (syncM m c).2.buf want).map (fun r => (r.1, { buf := r.2, pending := 0 }))
  else some (m, (syncM m c).2)

theorem syncM_wellFormed {m : Mem} {c : CursorState} {bs : List UInt8}
    (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs) :
    BufferWellFormed m (syncM m c).2.buf := by
  have h := bufferWellFormed_sync hc.buffer hc.fits (fun k hk => (hbytes.2 k hk).2)
  simpa [syncM] using h

/-- Consumes `EnsureFrame.wf`, `EnsureFrame.writable` and
`EnsureFrame.capBound`; not `EnsureFrame.total`. -/
theorem refill_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {c : CursorState} {want : Nat} {bs : List UInt8} {m' : Mem} {c' : CursorState}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    (hbw : BufferHeapWritable c.buf) (hneed : c.used + want < 2 ^ 64)
    (h : refillM ensure m c want = some (m', c')) :
    m'.WF ∧ CursorWellFormed m' c' ∧ CursorBytes m' c' bs ∧
      BufferHeapWritable c'.buf ∧ c'.pending = 0 ∧ want ≤ c'.room := by
  have hc1wf : CursorWellFormed m (syncM m c).2 := by
    refine ⟨syncM_wellFormed hc hbytes, ?_⟩
    simpa [syncM, CursorState.used] using hc.fits
  have hbytes1 : CursorBytes m (syncM m c).2 bs := by
    refine ⟨?_, ?_⟩
    · simpa [syncM, CursorState.used] using hbytes.1
    · intro k hk
      have hk' : k < c.used := by simpa [syncM, CursorState.used] using hk
      simpa [syncM] using hbytes.2 k hk'
  have hbw1 : BufferHeapWritable (syncM m c).2.buf := by
    intro p hp
    exact hbw p (by simpa [syncM] using hp)
  have hlen_sync : (syncM m c).2.buf.len = c.used := rfl
  unfold refillM at h
  by_cases hlt : (syncM m c).2.buf.cap - (syncM m c).2.buf.len < want
  · rw [if_pos hlt] at h
    obtain ⟨r, hr, hval⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨m1, b1⟩ := r
    cases hval
    have hneed' : (syncM m c).2.buf.len + want < 2 ^ 64 := by
      rw [hlen_sync]
      exact hneed
    have hlenle : (syncM m c).2.buf.len ≤ (syncM m c).2.buf.cap := by
      simpa [CursorState.used, syncM] using hc1wf.fits
    have hpost :=
      hEnsure m (syncM m c).2.buf want m1 b1 hwf hc1wf.buffer
        (bufferHeapWidth_of_writable hbw1) hneed' hr
    simp only [BufferEnsurePostFull] at hpost
    have hcore : BufferEnsurePost m (syncM m c).2.buf want m1 b1 := hpost.1
    have hprefix : ∀ k, k < (syncM m c).2.buf.len →
        BufferByte m1 b1 k = BufferByte m (syncM m c).2.buf k := hpost.2.1
    have hprefixInit : ∀ k, k < (syncM m c).2.buf.len →
        BufferInit m1 b1 k := hpost.2.2.1
    simp only [BufferEnsurePost] at hcore
    obtain ⟨hcapneed, hlen, hcapmono, hwfBuf, hstor, hheap⟩ :=
      hcore hneed' hlenle hc1wf.buffer.inlineCap
    have hwf1 : m1.WF :=
      hFrame.wf m (syncM m c).2.buf want m1 b1 hwf hc1wf.buffer hneed' hr
    have hbwOut : BufferHeapWritable b1 :=
      hFrame.writable m (syncM m c).2.buf want m1 b1 hwf hc1wf.buffer hneed' hbw1 hr
    refine ⟨hwf1, ⟨hwfBuf, ?_⟩, ?_, hbwOut, rfl, ?_⟩
    · show b1.len + 0 ≤ b1.cap
      omega
    · refine ⟨?_, ?_⟩
      · show bs.length = b1.len + 0
        rw [show bs.length = c.used from hbytes.1, ← hlen_sync, ← hlen]
        omega
      · intro k hk
        rw [show (⟨b1, 0⟩ : CursorState).used = b1.len + 0 from rfl] at hk
        have hk' : k < (syncM m c).2.buf.len := by
          rw [← hlen]
          omega
        have hk'' : k < c.used := by omega
        refine ⟨?_, ?_⟩
        · rw [hprefix k hk']
          simpa [syncM] using (hbytes.2 k hk'').1
        · exact hprefixInit k hk'
    · show want ≤ b1.cap - (b1.len + 0)
      omega
  · rw [if_neg hlt] at h
    cases h
    refine ⟨hwf, hc1wf, hbytes1, hbw1, rfl, ?_⟩
    show want ≤ (syncM m c).2.buf.cap - ((syncM m c).2.buf.len + 0)
    omega

/-- Consumes `EnsureFrame.wf`, `EnsureFrame.writable` and
`EnsureFrame.capBound` through `refill_spec`; not `EnsureFrame.total`. -/
theorem refill_room
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {c : CursorState} {want : Nat} {bs : List UInt8} {m' : Mem} {c' : CursorState}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    (hbw : BufferHeapWritable c.buf) (hneed : c.used + want < 2 ^ 64)
    (h : refillM ensure m c want = some (m', c')) : want ≤ c'.room :=
  (refill_spec ensure hwf hc hbytes hEnsure hFrame hbw hneed h).2.2.2.2.2

/-! ## Capacity and length of the write helpers -/

theorem setByte_cap {m : Mem} {b : BufferState} {k : Nat} {x : UInt8}
    {m' : Mem} {b' : BufferState} (h : setByte m b k x = some (m', b')) :
    b'.cap = b.cap := by
  cases hb : b.heap with
  | none =>
      have h1 : setByte m b k x =
          some (m, { b with storage := fun j => if j = k then x else b.storage j }) := by
        simp [setByte, hb]
      rw [h1] at h
      cases h
      rfl
  | some p =>
      simp only [setByte, hb] at h
      cases hs : p.store? m k x.toNat with
      | error e =>
          simp only [hs] at h
          cases h
      | ok m2 =>
          simp only [hs] at h
          cases h
          rfl

theorem setBytes_cap {m : Mem} {b : BufferState} {k : Nat} {bs : List UInt8}
    {m' : Mem} {b' : BufferState} (h : setBytes m b k bs = some (m', b')) :
    b'.cap = b.cap := by
  induction bs generalizing m b k with
  | nil => cases h; rfl
  | cons x xs ih =>
      cases hs : setByte m b k x with
      | none =>
          have h1 : setBytes m b k (x :: xs) = none := by
            simp [setBytes, setBytesFrom, hs]
          rw [h1] at h
          cases h
      | some r =>
          obtain ⟨m1, b1⟩ := r
          have h1 : setBytes m b k (x :: xs) = setBytes m1 b1 (k + 1) xs := by
            simp [setBytes, setBytesFrom, hs]
          rw [h1] at h
          rw [ih h, setByte_cap hs]

/-- A single buffer byte write keeps the recorded length. -/
theorem setByte_len {m : Mem} {b : BufferState} {k : Nat} {x : UInt8}
    {m' : Mem} {b' : BufferState} (h : setByte m b k x = some (m', b')) :
    b'.len = b.len := by
  cases hb : b.heap with
  | none =>
      have h1 : setByte m b k x =
          some (m, { b with storage := fun j => if j = k then x else b.storage j }) := by
        simp [setByte, hb]
      rw [h1] at h
      cases h
      rfl
  | some p =>
      simp only [setByte, hb] at h
      cases hs : p.store? m k x.toNat with
      | error e =>
          simp only [hs] at h
          cases h
      | ok m2 =>
          simp only [hs] at h
          cases h
          rfl

theorem setBytes_len {m : Mem} {b : BufferState} {k : Nat} {bs : List UInt8}
    {m' : Mem} {b' : BufferState} (h : setBytes m b k bs = some (m', b')) :
    b'.len = b.len := by
  induction bs generalizing m b k with
  | nil => cases h; rfl
  | cons x xs ih =>
      cases hs : setByte m b k x with
      | none =>
          have h1 : setBytes m b k (x :: xs) = none := by
            simp [setBytes, setBytesFrom, hs]
          rw [h1] at h
          cases h
      | some r =>
          obtain ⟨m1, b1⟩ := r
          have h1 : setBytes m b k (x :: xs) = setBytes m1 b1 (k + 1) xs := by
            simp [setBytes, setBytesFrom, hs]
          rw [h1] at h
          have hlen := setByte_len hs
          rw [ih h, hlen]


/-! ## One-step write lemmas -/

theorem putByteStep {m1 : Mem} {c1 c : CursorState} {x : UInt8} {bs : List UInt8}
    {m2 : Mem} {b2 : BufferState}
    (hwf1 : m1.WF) (hwell1 : BufferWellFormed m1 c1.buf)
    (hbytes1 : CursorBytes m1 c1 bs) (hfit1 : c1.used ≤ c1.buf.cap)
    (hbw1 : BufferHeapWritable c1.buf) (hused1 : c1.used = c.used)
    (hk : c1.used < c1.buf.cap)
    (hstep : setByte m1 c1.buf c1.used x = some (m2, b2)) :
    m2.WF ∧ CursorWellFormed m2 { buf := b2, pending := c1.pending + 1 } ∧
      CursorBytes m2 { buf := b2, pending := c1.pending + 1 } (bs ++ [x]) ∧
      BufferHeapWritable b2 ∧
      (CursorState.used { buf := b2, pending := c1.pending + 1 } : Nat) = c.used + 1 := by
  have hspec := setByte_spec hwf1 hwell1 (bufferHeapWidth_of_writable hbw1) hk hstep
  obtain ⟨hwf2, hlen2, hcap2, hheap2, howner2, hstor2, hwell2, hbyte2, hinit2, houtB2,
    hnone2⟩ := hspec
  have hw2 : BufferHeapWritable b2 := fun p hp => hbw1 p (by rw [← hheap2]; exact hp)
  refine ⟨hwf2, ⟨hwell2, ?_⟩, ?_, hw2, ?_⟩
  · simp only [CursorState.used]
    have hk' := hk
    simp only [CursorState.used] at hk'
    omega
  · refine cursorBytes_append (m := m1) (c := c1) (b' := b2) (bs := bs) (s := [x])
      hbytes1 hfit1 hlen2 hcap2 ?_ ?_ ?_
    · intro i hi
      have hi0 : i = 0 := by simpa using hi
      subst hi0
      simpa using ⟨hbyte2, hinit2⟩
    · intro j hj hout
      refine houtB2 j hj ?_
      intro he
      exact hout 0 (by simp) (by simpa using he)
    · intro j hj hout hbi
      refine setBytes_init_frame (k := c1.used) (bs := [x]) (j := j)
        (bufferHeapWidth_of_writable hbw1) ?_ ?_ hbi
      · show setBytes m1 c1.buf c1.used [x] = some (m2, b2)
        unfold setBytes setBytesFrom
        rw [hstep]
        rfl
      · intro i hi
        exact hout i (by simpa using hi)
  · simp only [CursorState.used] at hused1 ⊢
    omega

theorem setBytesStep {m1 : Mem} {c1 c : CursorState} {s : List UInt8} {bs : List UInt8}
    {m2 : Mem} {b2 : BufferState}
    (hwf1 : m1.WF) (hwell1 : BufferWellFormed m1 c1.buf)
    (hbytes1 : CursorBytes m1 c1 bs) (hfit1 : c1.used ≤ c1.buf.cap)
    (hbw1 : BufferHeapWritable c1.buf) (hused1 : c1.used = c.used)
    (hk : ∀ i, i < s.length → c1.used + i < c1.buf.cap)
    (hstep : setBytes m1 c1.buf c1.used s = some (m2, b2)) :
    m2.WF ∧ CursorWellFormed m2 { buf := b2, pending := c1.pending + s.length } ∧
      CursorBytes m2 { buf := b2, pending := c1.pending + s.length } (bs ++ s) ∧
      BufferHeapWritable b2 ∧
      (CursorState.used { buf := b2, pending := c1.pending + s.length } : Nat) =
        c.used + s.length := by
  have hspec := setBytes_spec hwf1 hwell1 (bufferHeapWidth_of_writable hbw1) hk hstep
  obtain ⟨hwf2, hlen2, hcap2, hheap2, hwell2, hbyte2, houtB2, hnone2⟩ := hspec
  have hw2 : BufferHeapWritable b2 := fun p hp => hbw1 p (by rw [← hheap2]; exact hp)
  refine ⟨hwf2, ⟨hwell2, ?_⟩, ?_, hw2, ?_⟩
  · simp only [CursorState.used]
    have hk' := hk
    simp only [CursorState.used] at hk'
    have hfit1' := hfit1
    simp only [CursorState.used] at hfit1'
    rcases Nat.eq_zero_or_pos s.length with h0 | hpos
    · omega
    · have := hk' (s.length - 1) (by omega)
      omega
  · exact cursorBytes_append hbytes1 hfit1 hlen2 hcap2 hbyte2 houtB2
      (fun j hj hout hbi => setBytes_init_frame (bufferHeapWidth_of_writable hbw1) hstep hout hbi)
  · simp only [CursorState.used] at hused1 ⊢
    omega

/-! ## `putByte` -/

/-- `if (p == end) refill(16); p[0] = b; p += 1`. -/
def putByteM (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (m : Mem) (c : CursorState) (x : UInt8) : Option (Mem × CursorState) :=
  (if c.used = c.buf.cap then refillM ensure m c 16 else some (m, c)) >>= fun p1 =>
    (setByte p1.1 p1.2.buf p1.2.used x) >>= fun p2 =>
      some (p2.1, { buf := p2.2, pending := p1.2.pending + 1 })

/-- Consumes `EnsureFrame.wf`, `EnsureFrame.writable` and
`EnsureFrame.capBound` through `refill_spec` when the head is at the end. -/
theorem putByte_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {c : CursorState} {x : UInt8} {bs : List UInt8} {m' : Mem} {c' : CursorState}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    (hbw : BufferHeapWritable c.buf) (hneed : c.used + 16 < 2 ^ 64)
    (h : putByteM ensure m c x = some (m', c')) :
    m'.WF ∧ CursorWellFormed m' c' ∧ CursorBytes m' c' (bs ++ [x]) ∧
      BufferHeapWritable c'.buf ∧ c'.used = c.used + 1 := by
  unfold putByteM at h
  obtain ⟨r1, hr1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m1, c1⟩ := r1
  obtain ⟨r2, hr2, hfin⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m2, b2⟩ := r2
  cases hfin
  by_cases hfull : c.used = c.buf.cap
  · rw [if_pos hfull] at hr1
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      refill_spec ensure hwf hc hbytes hEnsure hFrame hbw hneed hr1
    have hused1 : c1.used = c.used := h3.1.symm.trans hbytes.1
    have hk : c1.used < c1.buf.cap := by
      simp only [CursorState.room] at h6
      have := h2.fits
      omega
    exact putByteStep h1 h2.buffer h3 h2.fits h4 hused1 hk hr2
  · rw [if_neg hfull] at hr1
    cases hr1
    have hk : c.used < c.buf.cap := by
      have := hc.fits
      omega
    exact putByteStep hwf hc.buffer hbytes hc.fits hbw rfl hk hr2

/-! ## `appendBytes` -/

/-- `if (s.len == 0) return; if (s.len > room) refill(s.len); copy; p += s.len`. -/
def appendBytesM (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (m : Mem) (c : CursorState) (s : List UInt8) : Option (Mem × CursorState) :=
  if s.length = 0 then some (m, c)
  else
    (if s.length > c.room then refillM ensure m c s.length else some (m, c)) >>= fun p1 =>
      (setBytes p1.1 p1.2.buf p1.2.used s) >>= fun p2 =>
        some (p2.1, { buf := p2.2, pending := p1.2.pending + s.length })

/-- Consumes `EnsureFrame.wf`, `EnsureFrame.writable` and
`EnsureFrame.capBound` through `refill_spec` on the growth branch only. -/
theorem appendBytes_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {c : CursorState} {s : List UInt8} {bs : List UInt8}
    {m' : Mem} {c' : CursorState}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    (hbw : BufferHeapWritable c.buf) (hneed : c.used + s.length < 2 ^ 64)
    (h : appendBytesM ensure m c s = some (m', c')) :
    m'.WF ∧ CursorWellFormed m' c' ∧ CursorBytes m' c' (bs ++ s) ∧
      BufferHeapWritable c'.buf ∧ c'.used = c.used + s.length := by
  unfold appendBytesM at h
  by_cases hnil : s.length = 0
  · rw [if_pos hnil] at h
    cases h
    refine ⟨hwf, hc, ?_, hbw, ?_⟩
    · have hs : s = [] := List.eq_nil_of_length_eq_zero hnil
      rw [hs, List.append_nil]
      exact hbytes
    · simp only [CursorState.used]
      omega
  · rw [if_neg hnil] at h
    obtain ⟨r1, hr1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨m1, c1⟩ := r1
    obtain ⟨r2, hr2, hfin⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨m2, b2⟩ := r2
    cases hfin
    by_cases hbig : s.length > c.room
    · rw [if_pos hbig] at hr1
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
        refill_spec ensure hwf hc hbytes hEnsure hFrame hbw hneed hr1
      have hused1 : c1.used = c.used := h3.1.symm.trans hbytes.1
      have hk : ∀ i, i < s.length → c1.used + i < c1.buf.cap :=
        fun i hi => used_add_lt_cap h2.fits h6 hi
      exact setBytesStep h1 h2.buffer h3 h2.fits h4 hused1 hk hr2
    · rw [if_neg hbig] at hr1
      cases hr1
      have hroom : s.length ≤ c.room := by omega
      have hk : ∀ i, i < s.length → c.used + i < c.buf.cap :=
        fun i hi => used_add_lt_cap hc.fits hroom hi
      exact setBytesStep hwf hc.buffer hbytes hc.fits hbw rfl hk hr2

/-! ## `putUnchecked` and the reserved scalar spellings -/

def putUncheckedM (m : Mem) (c : CursorState) (s : List UInt8) : Option (Mem × CursorState) :=
  (setBytes m c.buf c.used s) >>= fun r =>
    some (r.1, { buf := r.2, pending := c.pending + s.length })

def boolSpelling (value : Bool) : List UInt8 :=
  if value then [0x74, 0x72, 0x75, 0x65] else [0x66, 0x61, 0x6C, 0x73, 0x65]

def nullSpelling : List UInt8 := [0x6E, 0x75, 0x6C, 0x6C]

theorem boolSpelling_word :
    littleWord (boolSpelling true ++ List.replicate 4 0) = 0x0000000065757274 ∧
    littleWord (boolSpelling false ++ List.replicate 3 0) = 0x00000065736C6166 := by
  decide

theorem putUnchecked_spec {m : Mem} {c : CursorState} {s : List UInt8} {bs : List UInt8}
    {m' : Mem} {c' : CursorState}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hbw : BufferHeapWritable c.buf) (hroom : s.length ≤ c.room)
    (h : putUncheckedM m c s = some (m', c')) :
    m'.WF ∧ CursorWellFormed m' c' ∧ CursorBytes m' c' (bs ++ s) ∧
      BufferHeapWritable c'.buf ∧ c'.buf.cap = c.buf.cap := by
  unfold putUncheckedM at h
  obtain ⟨r2, hr2, hfin⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m2, b2⟩ := r2
  cases hfin
  have hk : ∀ i, i < s.length → c.used + i < c.buf.cap :=
    fun i hi => used_add_lt_cap hc.fits hroom hi
  have hstep := setBytesStep hwf hc.buffer hbytes hc.fits hbw rfl hk hr2
  exact ⟨hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1, setBytes_cap hr2⟩

/-! ## Success of the writers -/

theorem setByte_some {m : Mem} {b : BufferState} {k : Nat} {x : UInt8}
    (hb : BufferWellFormed m b) (hbw : BufferHeapWritable b) (hk : k < b.cap) :
    ∃ m' b', setByte m b k x = some (m', b') := by
  cases hp : b.heap with
  | none =>
      exact ⟨m, { b with storage := fun j => if j = k then x else b.storage j },
        by simp [setByte, hp]⟩
  | some p =>
      obtain ⟨hwid, hnc⟩ := hbw p hp
      obtain ⟨c, hc, hgen⟩ := hb.heapLive p hp
      have hoff := hb.heapOffset p hp
      have hext := hb.heapExtent p c hp hc hgen
      have hbnd : p.offset + k * p.width + p.width ≤ c.extent := by
        rw [hwid, hoff]
        omega
      obtain ⟨m', hstore⟩ := Ptr.writable_store (i := k) (v := x.toNat)
        ⟨hnc, c, hc, hgen, hbnd⟩
      exact ⟨m', b, by simp [setByte, hp, hstore]⟩

theorem setBytes_some {m : Mem} {b : BufferState} {k : Nat} {bs : List UInt8}
    (hwf : m.WF) (hb : BufferWellFormed m b) (hbw : BufferHeapWritable b)
    (hk : ∀ i, i < bs.length → k + i < b.cap) :
    ∃ m' b', setBytes m b k bs = some (m', b') := by
  induction bs generalizing m b k with
  | nil => exact ⟨m, b, by simp [setBytes, setBytesFrom]⟩
  | cons x xs ih =>
      have hk0 : k + 0 < b.cap := hk 0 (by simp)
      obtain ⟨m1, b1, hs⟩ := setByte_some (x := x) (k := k) hb hbw hk0
      have hspec := setByte_spec hwf hb (bufferHeapWidth_of_writable hbw) hk0 hs
      obtain ⟨hwf1, hlen1, hcap1, hheap1, howner1, hstor1, hwell1, hbyte1, hinit1,
        houtB1, hnone1⟩ := hspec
      have hbw1 : BufferHeapWritable b1 := by
        intro p hp
        exact hbw p (by rw [← hheap1]; exact hp)
      have hk' : ∀ i, i < xs.length → (k + 1) + i < b1.cap := by
        intro i hi
        have := hk (i + 1) (by simp [hi])
        omega
      obtain ⟨m2, b2, hs2⟩ := ih hwf1 hwell1 hbw1 hk'
      refine ⟨m2, b2, ?_⟩
      have h1 : setBytes m b k (x :: xs) = setBytes m1 b1 (k + 1) xs := by
        simp [setBytes, setBytesFrom, hs]
      rw [h1]
      exact hs2

theorem refillM_some
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (hFrame : EnsureFrame ensure)
    {m : Mem} {c : CursorState} {want : Nat} {bs : List UInt8}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hbw : BufferHeapWritable c.buf) (hneed : c.used + want < 2 ^ 64) :
    ∃ m' c', refillM ensure m c want = some (m', c') := by
  unfold refillM
  by_cases hlt : (syncM m c).2.buf.cap - (syncM m c).2.buf.len < want
  · rw [if_pos hlt]
    have hwf_sync : BufferWellFormed m (syncM m c).2.buf := syncM_wellFormed hc hbytes
    have hneed' : (syncM m c).2.buf.len + want < 2 ^ 64 := by
      rw [show (syncM m c).2.buf.len = c.used from rfl]
      exact hneed
    obtain ⟨r, hr⟩ := hFrame.total m (syncM m c).2.buf want hwf hwf_sync hneed'
    exact ⟨r.1, { buf := r.2, pending := 0 }, by
      rw [hr]
      rfl⟩
  · rw [if_neg hlt]
    exact ⟨m, (syncM m c).2, rfl⟩

/-- Consumes all four facts through `refillM_some` (`total`) and
`refill_spec` (`wf`, `writable`, `capBound`). -/
theorem appendBytesM_some
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    {m : Mem} {c : CursorState} {s : List UInt8} {bs : List UInt8}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hbw : BufferHeapWritable c.buf) (hneed : c.used + s.length < 2 ^ 64) :
    ∃ r, appendBytesM ensure m c s = some r := by
  unfold appendBytesM
  by_cases hnil : s.length = 0
  · rw [if_pos hnil]
    exact ⟨(m, c), rfl⟩
  · rw [if_neg hnil]
    by_cases hbig : s.length > c.room
    · rw [if_pos hbig]
      obtain ⟨m1, c1, hr⟩ := refillM_some ensure hFrame hwf hc hbytes hbw hneed
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
        refill_spec ensure hwf hc hbytes hEnsure hFrame hbw hneed hr
      have hk : ∀ i, i < s.length → c1.used + i < c1.buf.cap :=
        fun i hi => used_add_lt_cap h2.fits h6 hi
      obtain ⟨m2, b2, hs⟩ := setBytes_some h1 h2.buffer h4 hk
      refine ⟨(m2, { buf := b2, pending := c1.pending + s.length }), ?_⟩
      simp [hr, hs]
    · rw [if_neg hbig]
      have hroom : s.length ≤ c.room := by omega
      have hk : ∀ i, i < s.length → c.used + i < c.buf.cap :=
        fun i hi => used_add_lt_cap hc.fits hroom hi
      obtain ⟨m2, b2, hs⟩ := setBytes_some hwf hc.buffer hbw hk
      refine ⟨(m2, { buf := b2, pending := c.pending + s.length }), ?_⟩
      simp [hs]

/-! ## The `Refines` instance -/

def appendBytesProc (ensure : Mem → BufferState → Nat → Option (Mem × BufferState)) :
    SourceProc (CursorState × List UInt8 × List UInt8) (CursorState × List UInt8) where
  sourceText := appendBytesSourceText
  sourceSha256 := appendBytesSha256
  pre := fun m x =>
    CursorWellFormed m x.1 ∧ CursorBytes m x.1 x.2.1 ∧
      x.2.2.length ≤ x.1.room ∧ BufferHeapWritable x.1.buf ∧
      x.1.used + x.2.2.length < 2 ^ 64
  run := fun m x =>
    match appendBytesM ensure m x.1 x.2.2 with
    | some (m', c') => .ok (c', x.2.1 ++ x.2.2) m'
    | none => .error .noMemory m

/-- Consumes all four facts through `appendBytesM_some` (`total`) and
`appendBytes_spec` (`wf`, `writable`, `capBound`). -/
theorem appendBytes_refines_pinned
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure) :
    RefinesWithPin (appendBytesProc ensure) appendBytesSourceText appendBytesSha256
      (fun x => .ok (x.2.1 ++ x.2.2))
      (fun y m' d => y.2 = d ∧ CursorBytes m' y.1 d)
      (fun _m x y _m' => y.2 = x.2.1 ++ x.2.2) := by
  refine ⟨⟨?_, ?_, ?_⟩, rfl, rfl⟩
  · intro m x hm hpre y m' hrun
    obtain ⟨hc, hbytes, hroom, hbw, hneed⟩ := hpre
    obtain ⟨r, hr⟩ := appendBytesM_some ensure hEnsure hFrame hm hc hbytes hbw hneed
    obtain ⟨m0, c0⟩ := r
    simp only [appendBytesProc, hr] at hrun
    cases hrun
    have hspec := appendBytes_spec ensure hm hc hbytes hEnsure hFrame hbw hneed hr
    exact ⟨x.2.1 ++ x.2.2, rfl, ⟨rfl, hspec.2.2.1⟩, hspec.1, rfl⟩
  · intro m x hm hpre e m' herr
    obtain ⟨hc, hbytes, hroom, hbw, hneed⟩ := hpre
    obtain ⟨r, hr⟩ := appendBytesM_some ensure hEnsure hFrame hm hc hbytes hbw hneed
    obtain ⟨m0, c0⟩ := r
    simp only [appendBytesProc, hr] at herr
    cases herr
  · intro m x hm hpre f m' hfault
    obtain ⟨hc, hbytes, hroom, hbw, hneed⟩ := hpre
    obtain ⟨r, hr⟩ := appendBytesM_some ensure hEnsure hFrame hm hc hbytes hbw hneed
    obtain ⟨m0, c0⟩ := r
    simp only [appendBytesProc, hr] at hfault
    cases hfault

/-! ## Non-vacuity witnesses -/

def witnessBuffer : BufferState := ⟨fun _ => 0, none, none, 0, 512⟩

theorem witnessBuffer_wellFormed : BufferWellFormed Mem.empty witnessBuffer where
  lenLeCap := by decide
  inlineCap := by decide
  heapLive := by intro p hp; cases hp
  heapOffset := by intro p hp; cases hp
  heapExtent := by intro p c hp; cases hp
  heapPrefixInitialized := by intro p c hp; cases hp

theorem witness_cursor_empty :
    CursorWellFormed Mem.empty ⟨witnessBuffer, 0⟩ ∧
      CursorBytes Mem.empty ⟨witnessBuffer, 0⟩ [] ∧
      (⟨witnessBuffer, 0⟩ : CursorState).room = 512 := by
  refine ⟨⟨witnessBuffer_wellFormed, by decide⟩, ⟨by decide, ?_⟩, by decide⟩
  intro k hk
  exact absurd hk (Nat.not_lt_zero k)

theorem witness_cursor_room_zero :
    (⟨witnessBuffer, 0⟩ : CursorState).room = 0 ↔
      (⟨witnessBuffer, 0⟩ : CursorState).used =
        (⟨witnessBuffer, 0⟩ : CursorState).buf.cap :=
  cursor_room_zero_iff (by decide)

#print axioms bufferHeapWidth_of_writable
#print axioms ensureClamp
#print axioms witness_ensureFrame
#print axioms bufferByte_update_len
#print axioms bufferInit_update_len
#print axioms bufferWellFormed_sync
#print axioms getD_append_left
#print axioms getD_append_right
#print axioms setByte_frame
#print axioms setBytes_init_frame
#print axioms syncM_buf
#print axioms syncM_pending
#print axioms syncM_used
#print axioms cursorBytes_congr
#print axioms cursorWellFormed_congr
#print axioms cursorBytes_append
#print axioms used_add_lt_cap
#print axioms sync_spec
#print axioms reacquire_spec
#print axioms cursor_room_zero_iff
#print axioms syncM_wellFormed
#print axioms refill_spec
#print axioms refill_room
#print axioms setByte_cap
#print axioms setBytes_cap
#print axioms setByte_len
#print axioms setBytes_len
#print axioms putByteStep
#print axioms setBytesStep
#print axioms putByte_spec
#print axioms appendBytes_spec
#print axioms boolSpelling_word
#print axioms putUnchecked_spec
#print axioms setByte_some
#print axioms setBytes_some
#print axioms refillM_some
#print axioms appendBytesM_some
#print axioms appendBytes_refines_pinned
#print axioms witnessBuffer_wellFormed
#print axioms witness_cursor_empty
#print axioms witness_cursor_room_zero

end Zigolean.Theory.ZigSubset.Encoder
