/-
Source-level denotations for the remaining non-float `Encoder` methods
(`python/src/zigolean_dumps.zig:1200-1289`): `deinit`, `top`, `close`, the four
cursor bracket writers, `nullValue` and `boolValue`, together with the
`Cursor.putNewlineIndent` writer used for pretty `close` and the two
bracket-byte cursor writers: `bracketByteM` refills for the begin writers,
while `writeByteTail` writes directly for the end writers after `close` has
ensured room.

Each of the nine `Encoder` methods is pinned by its exact source text and
SHA-256 digest and transcribed over the committed `EncoderState`,
`CursorState`, `GuardState` and `BufferState` records. `close` and the bracket
writers preserve the shared buffer field (`e.buf = c.buf`) and compose
`guardPopSource`, the cursor newline/indent writer, `refill` and single-byte
stores. Their outcomes carry receiver, cursor and memory state on both success
and refusal (`CursorStep` / `ActionOutcome` / `CloseOutcome`): a refused
`refill` retains the preceding sync, an indent-loop refusal keeps earlier
bytes, and a guard pop in `close` or a container open in the bracket writers
remains visible after a later `noMemory` refusal. `floatValue` remains outside
this module because it uses f64 arithmetic and `std.fmt`.
-/
import Zigolean.Theory.ZigSubset.Encoder.EncoderMethodsSource

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zigolean.Theory.ZigSubset.Encoder

open Zigolean.Python.Dumps
open Zigolean.Theory.ZigSubset.MemoryModel

/-! ## Pinned source text -/

def encoderDeinitSourceText : String :=
  "    pub fn deinit(self: *Encoder) void {\n" ++
  "        self.buf.deinit();\n" ++
  "    }\n"

def encoderDeinitSha256 : String :=
  "d39dc0f7388740713c014666ff116e4113a722ac4e0882147e7dfa468a459801"

def encoderTopSourceText : String :=
  "    inline fn top(self: *Encoder, kind: ContainerKind) EncodeError!usize {\n" ++
  "        if (self.guard.depth == 0) return error.UnbalancedContainer;\n" ++
  "        const depth = self.guard.depth - 1;\n" ++
  "        if (self.kinds[depth] != kind) return error.UnbalancedContainer;\n" ++
  "        return depth;\n" ++
  "    }\n"

def encoderTopSha256 : String :=
  "ec8ce067cc08c793e0336fd2613b1fb8238fef565fa977ab5912c7c23d2fca00"

def encoderCloseSourceText : String :=
  "    inline fn close(\n" ++
  "        self: *Encoder,\n" ++
  "        c: *Cursor,\n" ++
  "        kind: ContainerKind,\n" ++
  "        comptime pretty: bool,\n" ++
  "    ) EncodeError!usize {\n" ++
  "        const depth = try self.top(kind);\n" ++
  "        self.guard.pop();\n" ++
  "        if (comptime pretty) {\n" ++
  "            if (self.opts.indent_2 and self.has_items[depth]) try c.putNewlineIndent(depth * 2);\n" ++
  "        }\n" ++
  "        if (c.room() == 0) try c.refill(scalar_room);\n" ++
  "        return depth;\n" ++
  "    }\n"

def encoderCloseSha256 : String :=
  "a60d3494a2fae34708e9863d505022da5e3dd88bf6ac7d74a9f7834405028324"

def encoderBeginArraySourceText : String :=
  "    pub inline fn beginArrayAt(\n" ++
  "        self: *Encoder,\n" ++
  "        c: *Cursor,\n" ++
  "        id: *const anyopaque,\n" ++
  "        comptime pretty: bool,\n" ++
  "    ) EncodeError!void {\n" ++
  "        try self.open(id, .array, pretty);\n" ++
  "        if (c.room() == 0) try c.refill(scalar_room);\n" ++
  "        c.p[0] = '[';\n" ++
  "        c.p += 1;\n" ++
  "    }\n"

def encoderBeginArraySha256 : String :=
  "2e11d4665d19a00260ca55211d45149e14807a80d2c13debe3f94c9b5c8a29f4"

def encoderEndArraySourceText : String :=
  "    pub inline fn endArrayAt(self: *Encoder, c: *Cursor, comptime pretty: bool) EncodeError!void {\n" ++
  "        _ = try self.close(c, .array, pretty);\n" ++
  "        c.p[0] = ']';\n" ++
  "        c.p += 1;\n" ++
  "    }\n"

def encoderEndArraySha256 : String :=
  "53fc17699231d73f08ccc0ce980b40190368b6bb60f9bb1bac8aa7aa01979310"

def encoderBeginObjectSourceText : String :=
  "    pub inline fn beginObjectAt(\n" ++
  "        self: *Encoder,\n" ++
  "        c: *Cursor,\n" ++
  "        id: *const anyopaque,\n" ++
  "        comptime pretty: bool,\n" ++
  "    ) EncodeError!void {\n" ++
  "        try self.open(id, .object, pretty);\n" ++
  "        if (c.room() == 0) try c.refill(scalar_room);\n" ++
  "        c.p[0] = '{';\n" ++
  "        c.p += 1;\n" ++
  "    }\n"

def encoderBeginObjectSha256 : String :=
  "3106d35d2805ab842451d4d3651a382e91857a6e1f15b5c09e90535075d735ae"

def encoderEndObjectSourceText : String :=
  "    pub inline fn endObjectAt(self: *Encoder, c: *Cursor, comptime pretty: bool) EncodeError!void {\n" ++
  "        _ = try self.close(c, .object, pretty);\n" ++
  "        c.p[0] = '}';\n" ++
  "        c.p += 1;\n" ++
  "    }\n"

def encoderEndObjectSha256 : String :=
  "314c63d1fb3246179f6bb2efb4c8dbdd976d8b623b2db86d516c5ab0e27359ac"

def encoderNullSourceText : String :=
  "    pub inline fn nullValue(self: *Encoder) EncodeError!void {\n" ++
  "        try self.buf.appendSlice(\"null\");\n" ++
  "    }\n"

def encoderNullSha256 : String :=
  "b218550d588efcbbcf8a9ee53ce2fad490364cb6c750d862bcb063e07721300b"

def encoderBoolSourceText : String :=
  "    pub inline fn boolValue(self: *Encoder, value: bool) EncodeError!void {\n" ++
  "        try self.buf.appendSlice(if (value) \"true\" else \"false\");\n" ++
  "    }\n"

def encoderBoolSha256 : String :=
  "de40216b8f89b4ecade2ccd7690658c8a977ee2c27e1523a1cf09c236f6cbc76"

theorem encoderTail_digests_shape :
    encoderDeinitSha256.length = 64 ∧ encoderTopSha256.length = 64 ∧
    encoderCloseSha256.length = 64 ∧ encoderBeginArraySha256.length = 64 ∧
    encoderEndArraySha256.length = 64 ∧ encoderBeginObjectSha256.length = 64 ∧
    encoderEndObjectSha256.length = 64 ∧ encoderNullSha256.length = 64 ∧
    encoderBoolSha256.length = 64 := by decide

/-! ## `deinit` -/

def encoderDeinit (m : Mem) (e : EncoderState) : Mem × EncoderState :=
  let r := deinitB freeOrKeep m e.buf
  (r.1, { e with buf := r.2 })

theorem encoderDeinit_obligation {m : Mem} {e : EncoderState}
    (hwf : m.WF) (hb : BufferWellFormed m e.buf)
    (hhealth : ∀ p c, e.buf.heap = some p → m.cells p.prov.id = some c →
      c.gen = p.prov.gen → c.refs = 0 ∧ c.borrows = 0)
    (hfreeOk : ∀ p, e.buf.heap = some p → ∃ m1, m.free? p = .ok m1) :
    BufferDeinitObligation m (encoderDeinit m e).1 e.buf
        (encoderDeinit m e).2.buf ∧
      (encoderDeinit m e).2.guard = e.guard ∧
      (encoderDeinit m e).2.kinds = e.kinds ∧
      (encoderDeinit m e).2.hasItems = e.hasItems ∧
      (encoderDeinit m e).2.opts = e.opts := by
  unfold encoderDeinit
  exact ⟨deinitB_obligation hwf hb hhealth hfreeOk, rfl, rfl, rfl, rfl⟩

/-! ## `top` -/

def topSource (e : EncoderState) (kind : ContainerKind) : Except SourceError Nat :=
  if e.guard.depth = 0 then .error .unbalancedContainer
  else
    let depth := e.guard.depth - 1
    if e.kinds depth ≠ kind then .error .unbalancedContainer
    else .ok depth

theorem top_spec (e : EncoderState) (kind : ContainerKind) :
    match topSource e kind with
    | .ok depth => depth + 1 = e.guard.depth ∧ e.kinds depth = kind
    | .error err => err = .unbalancedContainer ∧
        (e.guard.depth = 0 ∨
          (0 < e.guard.depth ∧ e.kinds (e.guard.depth - 1) ≠ kind)) := by
  unfold topSource
  by_cases h0 : e.guard.depth = 0
  · rw [if_pos h0]
    exact ⟨rfl, Or.inl h0⟩
  · rw [if_neg h0]
    by_cases hk : e.kinds (e.guard.depth - 1) = kind
    · have hne : ¬ (e.kinds (e.guard.depth - 1) ≠ kind) := by
        intro h
        exact h hk
      rw [if_neg hne]
      exact ⟨by omega, hk⟩
    · rw [if_pos hk]
      exact ⟨rfl, Or.inr ⟨Nat.pos_of_ne_zero h0, hk⟩⟩

/-! ## Cursor newline/indent writer -/

/-- A state-carrying cursor step: success and refusal both retain the memory
and cursor state the source has reached (a failed refill retains its preceding
`sync`; a failed later indent chunk retains all earlier writes). -/
inductive CursorStep where
  | ok (m : Mem) (c : CursorState)
  | fail (m : Mem) (c : CursorState)

theorem cursorStep_ok_eq {m m' : Mem} {c c' : CursorState}
    (h : (CursorStep.ok m c : CursorStep) = .ok m' c') : m = m' ∧ c = c' := by
  injection h with hm hc
  exact ⟨hm, hc⟩

/-- `Cursor.refill` with a state on refusal: `sync` runs before the capacity
`ensure`, so a refused refill returns the synced buffer/pending state. -/
def refillTail
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (m : Mem) (c : CursorState) (want : Nat) : CursorStep :=
  let s := syncM m c
  if s.2.buf.cap - s.2.buf.len < want then
    match ensure s.1 s.2.buf want with
    | none => .fail s.1 s.2
    | some r => .ok r.1 { buf := r.2, pending := 0 }
  else .ok s.1 s.2

theorem refillTail_ok_refillM
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {c : CursorState} {want : Nat} {m' : Mem} {c' : CursorState}
    (h : refillTail ensure m c want = .ok m' c') :
    refillM ensure m c want = some (m', c') := by
  unfold refillTail at h
  simp only [syncM] at h
  unfold refillM
  simp only [syncM]
  by_cases hlt : c.buf.cap - c.used < want
  · cases he : ensure m { c.buf with len := c.used } want with
    | none => simp [hlt, he] at h
    | some r =>
        simp [hlt, he] at h
        obtain ⟨hm, hc⟩ := h
        simp [hlt, he, hm, hc]
  · simp [hlt] at h
    obtain ⟨hm, hc⟩ := h
    simp [hlt, hm, hc]

theorem refillTail_fail_shape
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {c : CursorState} {want : Nat} {m' : Mem} {c' : CursorState}
    (h : refillTail ensure m c want = .fail m' c') :
    m' = (syncM m c).1 ∧ c' = (syncM m c).2 := by
  unfold refillTail at h
  simp only [syncM] at h
  by_cases hlt : c.buf.cap - c.used < want
  · cases he : ensure m { c.buf with len := c.used } want with
    | none =>
        simp [hlt, he] at h
        obtain ⟨hm, hc⟩ := h
        simp [syncM, hm, hc]
    | some r => simp [hlt, he] at h
  · simp [hlt] at h

theorem refillTail_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {c : CursorState} {want : Nat} {bs : List UInt8}
    {m' : Mem} {c' : CursorState}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    (hbw : BufferHeapWritable c.buf) (hneed : c.used + want < 2 ^ 64)
    (h : refillTail ensure m c want = .ok m' c') :
    m'.WF ∧ CursorWellFormed m' c' ∧ CursorBytes m' c' bs ∧
      BufferHeapWritable c'.buf ∧ c'.pending = 0 ∧ want ≤ c'.room :=
  refill_spec ensure hwf hc hbytes hEnsure hFrame hbw hneed
    (refillTail_ok_refillM ensure h)

def putByteTail
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (m : Mem) (c : CursorState) (x : UInt8) : CursorStep :=
  match (if c.used = c.buf.cap then refillTail ensure m c 16 else .ok m c) with
  | .fail m1 c1 => .fail m1 c1
  | .ok m1 c1 =>
      match setByte m1 c1.buf c1.used x with
      | none => .fail m1 c1
      | some r => .ok r.1 { buf := r.2, pending := c1.pending + 1 }

theorem putByteTail_ok_putByteM
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {c : CursorState} {x : UInt8} {m' : Mem} {c' : CursorState}
    (h : putByteTail ensure m c x = .ok m' c') :
    putByteM ensure m c x = some (m', c') := by
  unfold putByteTail at h
  unfold putByteM
  by_cases hfull : c.used = c.buf.cap
  · rw [if_pos hfull] at h ⊢
    cases hr : refillTail ensure m c 16 with
    | fail m1 c1 => simp [hr] at h
    | ok m1 c1 =>
        simp only [hr] at h
        rw [refillTail_ok_refillM ensure hr]
        cases hs : setByte m1 c1.buf c1.used x with
        | none => simp [hs] at h
        | some r =>
            simp only [hs] at h
            cases h
            simp [hs]
  · rw [if_neg hfull] at h ⊢
    cases hs : setByte m c.buf c.used x with
    | none => simp [hs] at h
    | some r =>
        simp only [hs] at h
        cases h
        simp [hs]

theorem putByteTail_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {c : CursorState} {x : UInt8} {bs : List UInt8}
    {m' : Mem} {c' : CursorState}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    (hbw : BufferHeapWritable c.buf)
    (hneed : c.used + 16 < 2 ^ 64)
    (h : putByteTail ensure m c x = .ok m' c') :
    m'.WF ∧ CursorWellFormed m' c' ∧ CursorBytes m' c' (bs ++ [x]) ∧
      BufferHeapWritable c'.buf ∧ c'.used = c.used + 1 :=
  putByte_spec ensure hwf hc hbytes hEnsure hFrame hbw hneed
    (putByteTail_ok_putByteM ensure h)

/-- Fuel-indexed transcription of `Cursor.putNewlineIndent`'s space loop: each
iteration writes `min left room` spaces, refilling `min left 256` when the
cursor is full.  A later refusal returns the accumulated memory/cursor state
(the synced refill, newline, and earlier space chunks). -/
def indentLoopFuel
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState)) :
    Nat → Nat → Mem → CursorState → CursorStep
  | 0, left, m, c => if left = 0 then .ok m c else .fail m c
  | fuel + 1, left, m, c =>
      if left = 0 then .ok m c
      else
        match (if c.room = 0 then refillTail ensure m c (Nat.min left 256) else .ok m c) with
        | .fail m1 c1 => .fail m1 c1
        | .ok m1 c1 =>
            if Nat.min left c1.room = 0 then .fail m1 c1
            else
              match setBytes m1 c1.buf c1.used
                  (List.replicate (Nat.min left c1.room) 0x20) with
              | none => .fail m1 c1
              | some r2 =>
                  indentLoopFuel ensure fuel (left - Nat.min left c1.room) r2.1
                    { buf := r2.2, pending := c1.pending + Nat.min left c1.room }

def putNewlineIndentM
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (m : Mem) (c : CursorState) (width : Nat) : CursorStep :=
  match putByteTail ensure m c 0x0A with
  | .fail m1 c1 => .fail m1 c1
  | .ok m1 c1 => indentLoopFuel ensure width width m1 c1

private theorem replicate_add_u8 (a b : Nat) :
    List.replicate (a + b) (0x20 : UInt8) =
      List.replicate a 0x20 ++ List.replicate b 0x20 := by
  induction a with
  | zero => simp
  | succ a ih =>
      rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih]
      simp only [List.cons_append]

theorem indentLoopFuel_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure) :
    ∀ (fuel left : Nat) {m : Mem} {c : CursorState} {m' : Mem} {c' : CursorState}
      {bs : List UInt8},
      left ≤ fuel →
      m.WF → CursorWellFormed m c → CursorBytes m c bs →
      BufferHeapWritable c.buf →
      c.used + left + 256 < 2 ^ 64 →
      indentLoopFuel ensure fuel left m c = .ok m' c' →
      m'.WF ∧ CursorWellFormed m' c' ∧
        CursorBytes m' c' (bs ++ List.replicate left 0x20) ∧
        BufferHeapWritable c'.buf ∧ c'.used = c.used + left := by
  intro fuel
  induction fuel with
  | zero =>
      intro left m c m' c' bs hle hwf hc hbytes hbw hneed h
      have hleft0 : left = 0 := by omega
      subst hleft0
      simp only [indentLoopFuel] at h
      obtain ⟨hm, hc0⟩ := cursorStep_ok_eq h
      rw [← hm, ← hc0]
      simp only [List.replicate_zero, List.append_nil]
      exact ⟨hwf, hc, hbytes, hbw, by simp⟩
  | succ fuel ih =>
      intro left m c m' c' bs hle hwf hc hbytes hbw hneed h
      by_cases hleft : left = 0
      · subst hleft
        simp only [indentLoopFuel] at h
        obtain ⟨hm, hc0⟩ := cursorStep_ok_eq h
        rw [← hm, ← hc0]
        simp only [List.replicate_zero, List.append_nil]
        exact ⟨hwf, hc, hbytes, hbw, by simp⟩
      · have hleftpos : 0 < left := Nat.pos_of_ne_zero hleft
        simp only [indentLoopFuel, if_neg hleft] at h
        cases hstep : (if c.room = 0 then refillTail ensure m c (Nat.min left 256)
            else .ok m c) with
        | fail m1 c1 =>
            simp only [hstep] at h
            cases h
        | ok m1 c1 =>
            simp only [hstep] at h
            have hcommon :
                m1.WF ∧ CursorWellFormed m1 c1 ∧ CursorBytes m1 c1 bs ∧
                  BufferHeapWritable c1.buf ∧ c1.used = c.used ∧ 0 < c1.room := by
              by_cases hroom : c.room = 0
              · have hs : refillTail ensure m c (Nat.min left 256) = .ok m1 c1 := by
                  simpa [if_pos hroom] using hstep
                have hneedRef : c.used + Nat.min left 256 < 2 ^ 64 := by
                  have hmin : Nat.min left 256 ≤ 256 := Nat.min_le_right _ _
                  omega
                obtain ⟨h1wf, h1c, h1bytes, h1bw, h1pend, h1room⟩ :=
                  refillTail_spec ensure hwf hc hbytes hEnsure hFrame hbw hneedRef hs
                have hused1 : c1.used = c.used := by
                  rw [← h1bytes.1, hbytes.1]
                have hroompos : 0 < c1.room := by
                  have hminpos : 0 < Nat.min left 256 :=
                    Nat.lt_min.mpr ⟨hleftpos, by decide⟩
                  omega
                exact ⟨h1wf, h1c, h1bytes, h1bw, hused1, hroompos⟩
              · have hs : (CursorStep.ok m c : CursorStep) = .ok m1 c1 := by
                  simpa [if_neg hroom] using hstep
                obtain ⟨hm, hc0⟩ := cursorStep_ok_eq hs
                have hroompos : 0 < c1.room := by
                  rw [← hc0]
                  exact Nat.pos_of_ne_zero hroom
                refine ⟨?_, ?_, ?_, ?_, ?_, hroompos⟩
                · rw [← hm]; exact hwf
                · rw [← hm, ← hc0]; exact hc
                · rw [← hm, ← hc0]; exact hbytes
                · rw [← hc0]; exact hbw
                · rw [← hc0]
            obtain ⟨h1wf, h1c, h1bytes, h1bw, hused1, hroompos⟩ := hcommon
            by_cases hchunk0 : Nat.min left c1.room = 0
            · simp only [if_pos hchunk0] at h
              cases h
            · simp only [if_neg hchunk0] at h
              cases hs2 : setBytes m1 c1.buf c1.used
                  (List.replicate (Nat.min left c1.room) 0x20) with
              | none =>
                  simp only [hs2] at h
                  cases h
              | some r2 =>
                  obtain ⟨m2, b2⟩ := r2
                  simp only [hs2] at h
                  have hchunkpos : 0 < Nat.min left c1.room :=
                    Nat.pos_of_ne_zero hchunk0
                  have hchunkLe : Nat.min left c1.room ≤ left := Nat.min_le_left _ _
                  have hchunkRoom : Nat.min left c1.room ≤ c1.room := Nat.min_le_right _ _
                  have hk : ∀ i, i < Nat.min left c1.room →
                      c1.used + i < c1.buf.cap :=
                    fun i hi => used_add_lt_cap h1c.fits hchunkRoom hi
                  obtain ⟨h2wf, h2c, h2bytes, h2bw, h2used⟩ :=
                    setBytesStep (s := List.replicate (Nat.min left c1.room) 0x20)
                      h1wf h1c.buffer h1bytes h1c.fits h1bw hused1
                      (by simpa only [List.length_replicate] using hk) hs2
                  simp only [List.length_replicate] at h2c h2bytes h2used
                  have hle' : left - Nat.min left c1.room ≤ fuel := by omega
                  have hneed' :
                      (CursorState.used
                          { buf := b2,
                            pending := c1.pending + Nat.min left c1.room } : Nat) +
                        (left - Nat.min left c1.room) + 256 < 2 ^ 64 := by
                    rw [h2used]
                    omega
                  obtain ⟨h'wf, h'c, h'bytes, h'bw, h'used⟩ :=
                    ih (left - Nat.min left c1.room) hle' h2wf h2c h2bytes h2bw hneed' h
                  have hrep :
                      List.replicate (Nat.min left c1.room) (0x20 : UInt8) ++
                          List.replicate (left - Nat.min left c1.room) 0x20 =
                        List.replicate left 0x20 := by
                    have hsum :
                        left = Nat.min left c1.room + (left - Nat.min left c1.room) := by
                      omega
                    calc
                      List.replicate (Nat.min left c1.room) (0x20 : UInt8) ++
                          List.replicate (left - Nat.min left c1.room) 0x20
                          = List.replicate
                              (Nat.min left c1.room + (left - Nat.min left c1.room))
                              0x20 := (replicate_add_u8 _ _).symm
                      _ = List.replicate left 0x20 := by rw [← hsum]
                  have hbytes' : CursorBytes m' c' (bs ++ List.replicate left 0x20) := by
                    have hb := h'bytes
                    rw [List.append_assoc] at hb
                    rwa [hrep] at hb
                  have hused' : c'.used = c.used + left := by
                    rw [h'used, h2used]
                    omega
                  exact ⟨h'wf, h'c, hbytes', h'bw, hused'⟩

theorem putNewlineIndent_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {c : CursorState} {width : Nat} {bs : List UInt8}
    {m' : Mem} {c' : CursorState}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    (hbw : BufferHeapWritable c.buf)
    (hneed : c.used + width + 257 < 2 ^ 64)
    (h : putNewlineIndentM ensure m c width = .ok m' c') :
    m'.WF ∧ CursorWellFormed m' c' ∧
      CursorBytes m' c' (bs ++ [0x0A] ++ List.replicate width 0x20) ∧
      BufferHeapWritable c'.buf ∧ c'.used = c.used + 1 + width := by
  unfold putNewlineIndentM at h
  cases hb : putByteTail ensure m c 0x0A with
  | fail m1 c1 => simp only [hb] at h; cases h
  | ok m1 c1 =>
      simp only [hb] at h
      have hneedByte : c.used + 16 < 2 ^ 64 := by omega
      obtain ⟨h1wf, h1c, h1bytes, h1bw, h1used⟩ :=
        putByteTail_spec ensure hwf hc hbytes hEnsure hFrame hbw hneedByte hb
      have hneedLoop : c1.used + width + 256 < 2 ^ 64 := by
        rw [h1used]
        omega
      obtain ⟨h2wf, h2c, h2bytes, h2bw, h2used⟩ :=
        indentLoopFuel_spec ensure hEnsure hFrame width width
          (Nat.le_refl width) h1wf h1c h1bytes h1bw hneedLoop h
      refine ⟨h2wf, h2c, ?_, h2bw, ?_⟩
      · have hlist : (bs ++ [0x0A]) ++ List.replicate width 0x20 =
            bs ++ [0x0A] ++ List.replicate width 0x20 := by
          simp only [List.append_assoc]
        rwa [hlist] at h2bytes
      · rw [h2used, h1used]

/-! ## Bracket cursor byte and refill finisher -/

def bracketByteM
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (m : Mem) (c : CursorState) (b : UInt8) : CursorStep :=
  match (if c.room = 0 then refillTail ensure m c scalarRoom else .ok m c) with
  | .fail m1 c1 => .fail m1 c1
  | .ok m1 c1 =>
      match setByte m1 c1.buf c1.used b with
      | none => .fail m1 c1
      | some r => .ok r.1 { buf := r.2, pending := c1.pending + 1 }

theorem bracketByte_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {c : CursorState} {b : UInt8} {bs : List UInt8}
    {m' : Mem} {c' : CursorState}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    (hbw : BufferHeapWritable c.buf)
    (hneed : c.used + scalarRoom < 2 ^ 64)
    (h : bracketByteM ensure m c b = .ok m' c') :
    m'.WF ∧ CursorWellFormed m' c' ∧ CursorBytes m' c' (bs ++ [b]) ∧
      BufferHeapWritable c'.buf ∧ c'.used = c.used + 1 := by
  unfold bracketByteM at h
  cases hstep : (if c.room = 0 then refillTail ensure m c scalarRoom else .ok m c) with
  | fail m1 c1 =>
      simp only [hstep] at h
      cases h
  | ok m1 c1 =>
      simp only [hstep] at h
      by_cases hroom : c.room = 0
      · have hs : refillTail ensure m c scalarRoom = .ok m1 c1 := by
          simpa [if_pos hroom] using hstep
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
          refillTail_spec ensure hwf hc hbytes hEnsure hFrame hbw hneed hs
        have hused1 : c1.used = c.used := by
          rw [← h3.1, hbytes.1]
        have hk : c1.used < c1.buf.cap := by
          have hfit := h2.fits
          have hsr : 0 < scalarRoom := by decide
          simp only [CursorState.room] at h6
          omega
        cases hs2 : setByte m1 c1.buf c1.used b with
        | none => simp only [hs2] at h; cases h
        | some r2 =>
            obtain ⟨m2, b2⟩ := r2
            simp only [hs2] at h
            obtain ⟨hm, hc0⟩ := cursorStep_ok_eq h
            rw [← hm, ← hc0]
            exact putByteStep h1 h2.buffer h3 h2.fits h4 hused1 hk hs2
      · have hs : (CursorStep.ok m c : CursorStep) = .ok m1 c1 := by
          simpa [if_neg hroom] using hstep
        obtain ⟨hm1, hc1⟩ := cursorStep_ok_eq hs
        have hpos : 0 < c1.room := by
          rw [← hc1]; exact Nat.pos_of_ne_zero hroom
        have hroomC : 0 < c.room := Nat.pos_of_ne_zero hroom
        have hfitC := hc.fits
        have hkC : c.used < c.buf.cap := by
          simp only [CursorState.room] at hroomC
          omega
        have hk : c1.used < c1.buf.cap := by
          rw [← hc1]; exact hkC
        have hwf1 : m1.WF := by rw [← hm1]; exact hwf
        have hc1w : CursorWellFormed m1 c1 := by
          rw [← hm1, ← hc1]; exact hc
        have hbytes1 : CursorBytes m1 c1 bs := by
          rw [← hm1, ← hc1]; exact hbytes
        have hbw1 : BufferHeapWritable c1.buf := by
          rw [← hc1]; exact hbw
        have hused1 : c1.used = c.used := by rw [← hc1]
        cases hs2 : setByte m1 c1.buf c1.used b with
        | none => simp only [hs2] at h; cases h
        | some r2 =>
            obtain ⟨m2, b2⟩ := r2
            simp only [hs2] at h
            obtain ⟨hm, hc0⟩ := cursorStep_ok_eq h
            rw [← hm, ← hc0]
            exact putByteStep hwf1 hc1w.buffer hbytes1 hc1w.fits hbw1 hused1 hk hs2

def finishRefill
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (m : Mem) (c : CursorState) : CursorStep :=
  if c.room = 0 then refillTail ensure m c scalarRoom else .ok m c

theorem finishRefill_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {c : CursorState} {m' : Mem} {c' : CursorState} {bs : List UInt8}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    (hbw : BufferHeapWritable c.buf)
    (hneed : c.used + scalarRoom < 2 ^ 64)
    (h : finishRefill ensure m c = .ok m' c') :
    m'.WF ∧ CursorWellFormed m' c' ∧ CursorBytes m' c' bs ∧
      BufferHeapWritable c'.buf ∧ c'.used = c.used ∧ 0 < c'.room := by
  unfold finishRefill at h
  by_cases hroom : c.room = 0
  · rw [if_pos hroom] at h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      refillTail_spec ensure hwf hc hbytes hEnsure hFrame hbw hneed h
    have hused' : c'.used = c.used := by
      rw [← h3.1, hbytes.1]
    have hsr : 0 < scalarRoom := by decide
    exact ⟨h1, h2, h3, h4, hused', by omega⟩
  · rw [if_neg hroom] at h
    obtain ⟨hm, hc0⟩ := cursorStep_ok_eq h
    rw [← hm, ← hc0]
    refine ⟨hwf, hc, hbytes, hbw, rfl, Nat.pos_of_ne_zero hroom⟩

/-! ## `close` -/

/-- A state-carrying outcome for the cursor/receiver methods: both normal and
refusal results keep the encoder and cursor state the source has mutated. -/
inductive ActionOutcome where
  | ok (e : EncoderState) (c : CursorState) (m : Mem)
  | error (err : SourceError) (e : EncoderState) (c : CursorState) (m : Mem)

/-- The state-carrying outcome of `close`, which also returns the closed depth. -/
inductive CloseOutcome where
  | ok (depth : Nat) (e : EncoderState) (c : CursorState) (m : Mem)
  | error (err : SourceError) (e : EncoderState) (c : CursorState) (m : Mem)

theorem actionOutcome_error_eq {err e c m err' e' c' m'}
    (h : ActionOutcome.error err e c m = .error err' e' c' m') :
    err = err' ∧ e = e' ∧ c = c' ∧ m = m' := by
  injection h with h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- The indentation `close` writes after popping the container: a newline and
`2 * depth` spaces under `pretty`, `indent_2` and a nonempty container. -/
def closeIndent (e : EncoderState) (depth : Nat) (pretty : Bool) : List UInt8 :=
  if pretty && e.opts.indent2 && e.hasItems depth then
    0x0A :: List.replicate (depth * 2) 0x20
  else []

def applyIndent
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (m : Mem) (e : EncoderState) (c : CursorState) (depth : Nat)
    (pretty : Bool) : CursorStep :=
  if pretty && e.opts.indent2 && e.hasItems depth then
    putNewlineIndentM ensure m c (depth * 2)
  else .ok m c

theorem applyIndent_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {e : EncoderState} {c : CursorState} {depth : Nat} {pretty : Bool}
    {m1 : Mem} {c1 : CursorState} {bs : List UInt8}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    (hbw : BufferHeapWritable c.buf)
    (hneed : c.used + depth * 2 + 257 < 2 ^ 64)
    (h : applyIndent ensure m e c depth pretty = .ok m1 c1) :
    m1.WF ∧ CursorWellFormed m1 c1 ∧
      CursorBytes m1 c1 (bs ++ closeIndent e depth pretty) ∧
      BufferHeapWritable c1.buf ∧
      c1.used = c.used + (closeIndent e depth pretty).length := by
  unfold applyIndent at h
  by_cases hcond : (pretty && e.opts.indent2 && e.hasItems depth) = true
  · rw [if_pos hcond] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ :=
      putNewlineIndent_spec ensure hwf hc hbytes hEnsure hFrame hbw hneed h
    have hci : closeIndent e depth pretty =
        [0x0A] ++ List.replicate (depth * 2) 0x20 := by
      simp [closeIndent, hcond]
    refine ⟨h1, h2, ?_, h4, ?_⟩
    · rw [hci]
      simpa only [List.append_assoc] using h3
    · rw [hci]
      simp only [List.length_append, List.length_singleton, List.length_replicate]
      omega
  · rw [if_neg hcond] at h
    obtain ⟨hm, hc0⟩ := cursorStep_ok_eq h
    rw [← hm, ← hc0]
    have hci : closeIndent e depth pretty = [] := by
      simp [closeIndent, hcond]
    refine ⟨hwf, hc, ?_, hbw, ?_⟩
    · rw [hci, List.append_nil]
      exact hbytes
    · rw [hci]
      simp

def closeTail
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (m : Mem) (e : EncoderState) (c : CursorState) (depth : Nat)
    (pretty : Bool) : ActionOutcome :=
  let ePop : EncoderState := { e with guard := guardPopSource e.guard }
  match applyIndent ensure m e c depth pretty with
  | .fail m1 c1 => .error .noMemory { ePop with buf := c1.buf } c1 m1
  | .ok m1 c1 =>
      let e1 : EncoderState := { ePop with buf := c1.buf }
      match finishRefill ensure m1 c1 with
      | .fail m2 c2 => .error .noMemory { e1 with buf := c2.buf } c2 m2
      | .ok m2 c2 => .ok { e1 with buf := c2.buf } c2 m2

theorem closeTail_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {e : EncoderState} {c : CursorState} {depth : Nat} {pretty : Bool}
    {m' : Mem} {e' : EncoderState} {c' : CursorState} {bs : List UInt8}
    (hwf : m.WF) (hinv : GuardInv e.guard)
    (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    (hbw : BufferHeapWritable c.buf)
    (hneed : c.used + depth * 2 + 321 < 2 ^ 64)
    (h : closeTail ensure m e c depth pretty = .ok e' c' m') :
    e'.guard = guardPopSource e.guard ∧ GuardInv e'.guard ∧
      e'.kinds = e.kinds ∧ e'.hasItems = e.hasItems ∧ e'.opts = e.opts ∧
      e'.buf = c'.buf ∧ m'.WF ∧ CursorWellFormed m' c' ∧
      BufferWellFormed m' e'.buf ∧ BufferHeapWritable c'.buf ∧
      CursorBytes m' c' (bs ++ closeIndent e depth pretty) ∧
      c'.used = c.used + (closeIndent e depth pretty).length ∧
      0 < c'.room := by
  unfold closeTail at h
  cases ha : applyIndent ensure m e c depth pretty with
  | fail m1 c1 => simp [ha] at h
  | ok m1 c1 =>
      simp only [ha] at h
      have hneedApp : c.used + depth * 2 + 257 < 2 ^ 64 := by omega
      obtain ⟨h1wf, h1c, h1bytes, h1bw, h1used⟩ :=
        applyIndent_spec ensure hwf hc hbytes hEnsure hFrame hbw hneedApp ha
      cases hfr : finishRefill ensure m1 c1 with
      | fail m2 c2 => simp [hfr] at h
      | ok m2 c2 =>
          simp only [hfr] at h
          have hneedRef : c1.used + scalarRoom < 2 ^ 64 := by
            rw [h1used]
            have hcl : (closeIndent e depth pretty).length ≤ 1 + depth * 2 := by
              unfold closeIndent
              by_cases hc2 : (pretty && e.opts.indent2 && e.hasItems depth) = true
              · rw [if_pos hc2]
                simp only [List.length_cons, List.length_replicate]
                omega
              · rw [if_neg hc2]
                simp
            have hsr : scalarRoom = 64 := by decide
            omega
          obtain ⟨h2wf, h2c, h2bytes, h2bw, h2used, h2room⟩ :=
            finishRefill_spec ensure h1wf h1c h1bytes hEnsure hFrame h1bw hneedRef hfr
          cases h
          have hpop := guardPopSource_spec (g := e.guard) hinv
          refine ⟨rfl, hpop.1, rfl, rfl, rfl, rfl, h2wf, h2c, ?_, h2bw,
            h2bytes, ?_, h2room⟩
          · exact h2c.buffer
          · rw [h2used, h1used]

def closeSource
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (m : Mem) (e : EncoderState) (c : CursorState) (kind : ContainerKind)
    (pretty : Bool) : CloseOutcome :=
  match topSource e kind with
  | .error err => .error err e c m
  | .ok depth =>
      match closeTail ensure m e c depth pretty with
      | .error err e1 c1 m1 => .error err e1 c1 m1
      | .ok e1 c1 m1 => .ok depth e1 c1 m1

theorem closeTail_error_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {e : EncoderState} {c : CursorState} {depth : Nat} {pretty : Bool}
    {err : SourceError} {e' : EncoderState} {c' : CursorState} {m' : Mem}
    (h : closeTail ensure m e c depth pretty = .error err e' c' m') :
    err = .noMemory ∧
      e'.guard = guardPopSource e.guard ∧
      e'.kinds = e.kinds ∧ e'.hasItems = e.hasItems ∧ e'.opts = e.opts ∧
      e'.buf = c'.buf ∧
      ((applyIndent ensure m e c depth pretty = .fail m' c') ∨
        ∃ m1 c1, applyIndent ensure m e c depth pretty = .ok m1 c1 ∧
          finishRefill ensure m1 c1 = .fail m' c') := by
  unfold closeTail at h
  cases ha : applyIndent ensure m e c depth pretty with
  | fail m1 c1 =>
      simp only [ha] at h
      cases h
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl⟩
  | ok m1 c1 =>
      simp only [ha] at h
      cases hfr : finishRefill ensure m1 c1 with
      | fail m2 c2 =>
          simp only [hfr] at h
          cases h
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl,
            Or.inr ⟨m1, c1, rfl, hfr⟩⟩
      | ok m2 c2 => simp [hfr] at h

theorem close_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {e : EncoderState} {c : CursorState} {kind : ContainerKind}
    {pretty : Bool} {m' : Mem} {depth : Nat} {e' : EncoderState} {c' : CursorState}
    {bs : List UInt8}
    (hwf : m.WF) (hinv : GuardInv e.guard)
    (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    (hbw : BufferHeapWritable c.buf)
    (hneed : c.used + 2 * e.guard.depth + 321 < 2 ^ 64)
    (h : closeSource ensure m e c kind pretty = .ok depth e' c' m') :
    depth + 1 = e.guard.depth ∧
    e'.guard = guardPopSource e.guard ∧ GuardInv e'.guard ∧
    e'.kinds = e.kinds ∧ e'.hasItems = e.hasItems ∧ e'.opts = e.opts ∧
    e'.buf = c'.buf ∧ m'.WF ∧ CursorWellFormed m' c' ∧
    BufferWellFormed m' e'.buf ∧ BufferHeapWritable c'.buf ∧
    CursorBytes m' c' (bs ++ closeIndent e depth pretty) ∧
    c'.used = c.used + (closeIndent e depth pretty).length ∧
    0 < c'.room := by
  unfold closeSource at h
  cases htop : topSource e kind with
  | error err => simp [htop] at h
  | ok d =>
      simp only [htop] at h
      have ht := top_spec e kind
      rw [htop] at ht
      obtain ⟨hdEq, hkind⟩ := ht
      cases hct : closeTail ensure m e c d pretty with
      | error err e1 c1 m1 => simp [hct] at h
      | ok e1 c1 m1 =>
          simp only [hct] at h
          cases h
          have hneedTail : c.used + depth * 2 + 321 < 2 ^ 64 := by omega
          obtain ⟨hguardPop, hinv', hkinds, hhas, hopts, hbuf, hwf', hcw,
            hbwf, hbw', hbytes', hused', hroom⟩ :=
            closeTail_spec ensure hwf hinv hc hbytes hEnsure hFrame hbw hneedTail hct
          exact ⟨hdEq, hguardPop, hinv', hkinds, hhas, hopts, hbuf, hwf', hcw,
            hbwf, hbw', hbytes', hused', hroom⟩

theorem close_error_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {e : EncoderState} {c : CursorState} {kind : ContainerKind}
    {pretty : Bool} {err : SourceError} {e' : EncoderState} {c' : CursorState}
    {m' : Mem}
    (h : closeSource ensure m e c kind pretty = .error err e' c' m') :
    (err = .unbalancedContainer ∧ e' = e ∧ c' = c ∧ m' = m) ∨
    (err = .noMemory ∧
      e'.guard = guardPopSource e.guard ∧
      e'.kinds = e.kinds ∧ e'.hasItems = e.hasItems ∧ e'.opts = e.opts ∧
      e'.buf = c'.buf ∧
      ∃ depth0, topSource e kind = .ok depth0 ∧
        ((applyIndent ensure m e c depth0 pretty = .fail m' c') ∨
          ∃ m1 c1, applyIndent ensure m e c depth0 pretty = .ok m1 c1 ∧
            finishRefill ensure m1 c1 = .fail m' c')) := by
  unfold closeSource at h
  cases htop : topSource e kind with
  | error e0 =>
      simp only [htop] at h
      cases h
      have ht := top_spec e kind
      rw [htop] at ht
      exact Or.inl ⟨ht.1, rfl, rfl, rfl⟩
  | ok d =>
      simp only [htop] at h
      cases hct : closeTail ensure m e c d pretty with
      | error err0 e1 c1 m1 =>
          simp only [hct] at h
          cases h
          obtain ⟨hherr, hg, hk, hh, ho, hb, hdisj⟩ :=
            closeTail_error_spec ensure hct
          refine Or.inr ⟨hherr, hg, hk, hh, ho, hb, ?_⟩
          exact ⟨d, rfl, hdisj⟩
      | ok e1 c1 m1 => simp [hct] at h

/-! ## Bracket writers -/

def openByte : ContainerKind → UInt8
  | .array => 0x5B
  | .object => 0x7B

def closeByte : ContainerKind → UInt8
  | .array => 0x5D
  | .object => 0x7D

def beginAtSource
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (m : Mem) (e : EncoderState) (c : CursorState) (key : Nat)
    (kind : ContainerKind) (pretty : Bool) : ActionOutcome :=
  match openSource e key kind pretty with
  | .error err => .error err e c m
  | .ok (_, e1) =>
      match bracketByteM ensure m c (openByte kind) with
      | .fail m1 c1 => .error .noMemory { e1 with buf := c1.buf } c1 m1
      | .ok m1 c1 => .ok { e1 with buf := c1.buf } c1 m1

theorem beginAt_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {e : EncoderState} {c : CursorState} {key : Nat}
    {kind : ContainerKind} {pretty : Bool} {m' : Mem} {e' : EncoderState}
    {c' : CursorState} {bs : List UInt8}
    (hwf : m.WF) (hinv : GuardInv e.guard)
    (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    (hbw : BufferHeapWritable c.buf)
    (hneed : c.used + scalarRoom < 2 ^ 64)
    (h : beginAtSource ensure m e c key kind pretty = .ok e' c' m') :
    m'.WF ∧ CursorWellFormed m' c' ∧
      CursorBytes m' c' (bs ++ [openByte kind]) ∧
      BufferHeapWritable c'.buf ∧ e'.buf = c'.buf ∧
      e'.opts = e.opts ∧ e'.guard.depth = e.guard.depth + 1 ∧
      e'.guard.inStack key ∧ GuardInv e'.guard ∧
      e'.kinds e.guard.depth = kind ∧
      (∀ i, i ≠ e.guard.depth → e'.kinds i = e.kinds i) ∧
      e'.hasItems e.guard.depth =
        (if pretty = true ∧ e.opts.indent2 = true then false
         else e.hasItems e.guard.depth) ∧
      (∀ i, i ≠ e.guard.depth → e'.hasItems i = e.hasItems i) := by
  unfold beginAtSource at h
  cases hopen : openSource e key kind pretty with
  | error err => simp [hopen] at h
  | ok r =>
      obtain ⟨depth0, e1⟩ := r
      simp only [hopen] at h
      have ho := open_source_refines e key kind pretty hinv
      rw [hopen] at ho
      obtain ⟨hdEq, hgd, hinSt, hinv', hkinds, hkindOther, hopts, hhas,
        hhasOther⟩ := ho
      cases hbr : bracketByteM ensure m c (openByte kind) with
      | fail m1 c1 => simp [hbr] at h
      | ok m1 c1 =>
          simp only [hbr] at h
          cases h
          have hbrSpec := bracketByte_spec ensure hwf hc hbytes hEnsure hFrame hbw hneed hbr
          obtain ⟨h2wf, h2c, h2bytes, h2bw, h2used⟩ := hbrSpec
          subst depth0
          refine ⟨h2wf, h2c, h2bytes, h2bw, rfl, hopts, hgd, hinSt, hinv',
            hkinds, hkindOther, hhas, hhasOther⟩

theorem beginAt_error_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {e : EncoderState} {c : CursorState} {key : Nat}
    {kind : ContainerKind} {pretty : Bool} {err : SourceError}
    {e' : EncoderState} {c' : CursorState} {m' : Mem}
    (hinv : GuardInv e.guard)
    (h : beginAtSource ensure m e c key kind pretty = .error err e' c' m') :
    (err = .depthExceeded ∧ e' = e ∧ c' = c ∧ m' = m ∧
      1024 ≤ e.guard.depth) ∨
    (err = .circularReference ∧ e' = e ∧ c' = c ∧ m' = m ∧
      e.guard.depth < 1024 ∧ e.guard.inStack key) ∨
    (err = .noMemory ∧ e'.buf = c'.buf ∧
      e'.guard.depth = e.guard.depth + 1 ∧ e'.guard.inStack key ∧
      GuardInv e'.guard ∧ e'.opts = e.opts ∧
      e'.kinds e.guard.depth = kind ∧
      e'.hasItems e.guard.depth =
        (if pretty = true ∧ e.opts.indent2 = true then false
         else e.hasItems e.guard.depth) ∧
      ∃ depth0 e1, openSource e key kind pretty = .ok (depth0, e1) ∧
        bracketByteM ensure m c (openByte kind) = .fail m' c' ∧
        e'.guard = e1.guard ∧ e'.kinds = e1.kinds ∧
        e'.hasItems = e1.hasItems ∧ e'.opts = e1.opts) := by
  unfold beginAtSource at h
  cases hopen : openSource e key kind pretty with
  | error e0 =>
      simp only [hopen] at h
      cases h
      have ho := open_source_refines e key kind pretty hinv
      rw [hopen] at ho
      rcases ho with ⟨he0, hd⟩ | ⟨he0, hdlt, hmem⟩
      · exact Or.inl ⟨he0, rfl, rfl, rfl, hd⟩
      · exact Or.inr (Or.inl ⟨he0, rfl, rfl, rfl, hdlt, hmem⟩)
  | ok r =>
      obtain ⟨depth0, e1⟩ := r
      simp only [hopen] at h
      cases hbr : bracketByteM ensure m c (openByte kind) with
      | fail m1 c1 =>
          simp only [hbr] at h
          have ho := open_source_refines e key kind pretty hinv
          rw [hopen] at ho
          obtain ⟨hdEq, hgd, hinSt, hinv', hkinds, hkindOther, hopts, hhas,
            hhasOther⟩ := ho
          obtain ⟨he, hE, hC, hM⟩ := actionOutcome_error_eq h
          rw [← he, ← hE, ← hC, ← hM]
          have hkinds' : ({ e1 with buf := c1.buf } : EncoderState).kinds
              e.guard.depth = kind := by
            dsimp only
            rw [← hdEq]; exact hkinds
          have hhas' : ({ e1 with buf := c1.buf } : EncoderState).hasItems
              e.guard.depth =
              (if pretty = true ∧ e.opts.indent2 = true then false
               else e.hasItems e.guard.depth) := by
            dsimp only
            rw [← hdEq]; exact hhas
          exact Or.inr (Or.inr ⟨rfl, rfl, hgd, hinSt, hinv', hopts, hkinds',
            hhas', e.guard.depth, e1, by rw [hdEq], rfl, rfl, rfl, rfl, rfl⟩)
      | ok m1 c1 => simp [hbr] at h

def writeByteTail (m : Mem) (c : CursorState) (b : UInt8) : CursorStep :=
  match setByte m c.buf c.used b with
  | none => .fail m c
  | some r => .ok r.1 { buf := r.2, pending := c.pending + 1 }

theorem writeByteTail_fail_shape {m : Mem} {c : CursorState} {b : UInt8}
    {m' : Mem} {c' : CursorState}
    (h : writeByteTail m c b = .fail m' c') : m' = m ∧ c' = c := by
  unfold writeByteTail at h
  cases hs : setByte m c.buf c.used b with
  | none =>
      simp only [hs] at h
      cases h
      exact ⟨rfl, rfl⟩
  | some r => simp [hs] at h

theorem writeByteTail_spec
    {m : Mem} {c : CursorState} {b : UInt8} {bs : List UInt8}
    {m' : Mem} {c' : CursorState}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hbw : BufferHeapWritable c.buf)
    (hk : c.used < c.buf.cap)
    (h : writeByteTail m c b = .ok m' c') :
    m'.WF ∧ CursorWellFormed m' c' ∧ CursorBytes m' c' (bs ++ [b]) ∧
      BufferHeapWritable c'.buf ∧ c'.used = c.used + 1 := by
  unfold writeByteTail at h
  cases hs : setByte m c.buf c.used b with
  | none => simp only [hs] at h; cases h
  | some r2 =>
      obtain ⟨m2, b2⟩ := r2
      simp only [hs] at h
      obtain ⟨hm, hc0⟩ := cursorStep_ok_eq h
      rw [← hm, ← hc0]
      exact putByteStep hwf hc.buffer hbytes hc.fits hbw rfl hk hs

def endAtSource
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (m : Mem) (e : EncoderState) (c : CursorState) (kind : ContainerKind)
    (pretty : Bool) : ActionOutcome :=
  match closeSource ensure m e c kind pretty with
  | .error err e1 c1 m1 => .error err e1 c1 m1
  | .ok _ e1 c1 m1 =>
      match writeByteTail m1 c1 (closeByte kind) with
      | .fail m2 c2 => .error .noMemory { e1 with buf := c2.buf } c2 m2
      | .ok m2 c2 => .ok { e1 with buf := c2.buf } c2 m2

theorem endAt_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {e : EncoderState} {c : CursorState} {kind : ContainerKind}
    {pretty : Bool} {m' : Mem} {e' : EncoderState} {c' : CursorState}
    {bs : List UInt8}
    (hwf : m.WF) (hinv : GuardInv e.guard)
    (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    (hbw : BufferHeapWritable c.buf)
    (hneed : c.used + 2 * e.guard.depth + 385 < 2 ^ 64)
    (h : endAtSource ensure m e c kind pretty = .ok e' c' m') :
    m'.WF ∧ CursorWellFormed m' c' ∧ BufferWellFormed m' e'.buf ∧
      CursorBytes m' c'
        ((bs ++ closeIndent e (e.guard.depth - 1) pretty) ++ [closeByte kind]) ∧
      BufferHeapWritable c'.buf ∧ e'.buf = c'.buf ∧ GuardInv e'.guard ∧
      e'.guard = guardPopSource e.guard ∧ e'.kinds = e.kinds ∧
      e'.hasItems = e.hasItems ∧ e'.opts = e.opts := by
  unfold endAtSource at h
  cases hclose : closeSource ensure m e c kind pretty with
  | error err e1 c1 m1 => simp [hclose] at h
  | ok depth e1 c1 m1 =>
      simp only [hclose] at h
      have hneedClose : c.used + 2 * e.guard.depth + 321 < 2 ^ 64 := by omega
      obtain ⟨hdEq, hpop, hinv1, hkinds1, hhas1, hopts1, hbuf1, hwf1, hc1,
        hbwf1, hbw1, hbytes1, hused1, hroom1⟩ :=
        close_spec ensure hwf hinv hc hbytes hEnsure hFrame hbw hneedClose hclose
      cases hbr : writeByteTail m1 c1 (closeByte kind) with
      | fail m2 c2 => simp [hbr] at h
      | ok m2 c2 =>
          simp only [hbr] at h
          cases h
          have hk : c1.used < c1.buf.cap := by
            have hfit := hc1.fits
            simp only [CursorState.room] at hroom1
            omega
          obtain ⟨h2wf, h2c, h2bytes, h2bw, h2used⟩ :=
            writeByteTail_spec hwf1 hc1 hbytes1 hbw1 hk hbr
          have hdval : depth = e.guard.depth - 1 := by omega
          have hbytes2 : CursorBytes m' c'
              ((bs ++ closeIndent e (e.guard.depth - 1) pretty) ++ [closeByte kind]) := by
            rw [← hdval]
            exact h2bytes
          refine ⟨h2wf, h2c, ?_, hbytes2, h2bw, rfl, hinv1, hpop, hkinds1,
            hhas1, hopts1⟩
          simpa using h2c.buffer

theorem endAt_error_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {e : EncoderState} {c : CursorState} {kind : ContainerKind}
    {pretty : Bool} {err : SourceError} {e' : EncoderState} {c' : CursorState}
    {m' : Mem}
    (hinv : GuardInv e.guard)
    (h : endAtSource ensure m e c kind pretty = .error err e' c' m') :
    (err = .unbalancedContainer ∧ e' = e ∧ c' = c ∧ m' = m) ∨
    (err = .noMemory ∧
      ((∃ depth e1 c1 m1,
          closeSource ensure m e c kind pretty = .ok depth e1 c1 m1 ∧
          writeByteTail m1 c1 (closeByte kind) = .fail m' c' ∧
          e' = { e1 with buf := c'.buf } ∧ c' = c1 ∧ m' = m1) ∨
       (∃ e1 c1 m1,
          closeSource ensure m e c kind pretty = .error err e1 c1 m1 ∧
          e' = e1 ∧ c' = c1 ∧ m' = m1))) := by
  unfold endAtSource at h
  cases hclose : closeSource ensure m e c kind pretty with
  | error err0 e1 c1 m1 =>
      simp only [hclose] at h
      cases h
      rcases close_error_spec ensure hclose with
        ⟨hue, hE0, hC0, hM0⟩ | ⟨hno, -⟩
      · rw [hue, hE0, hC0, hM0]
        exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
      · exact Or.inr ⟨hno, Or.inr ⟨e', c', m', rfl, rfl, rfl, rfl⟩⟩
  | ok depth e1 c1 m1 =>
      simp only [hclose] at h
      cases hbr : writeByteTail m1 c1 (closeByte kind) with
      | fail m2 c2 =>
          simp only [hbr] at h
          obtain ⟨he, hE, hC, hM⟩ := actionOutcome_error_eq h
          rw [← he, ← hE, ← hC, ← hM]
          obtain ⟨hm2, hc2⟩ := writeByteTail_fail_shape hbr
          exact Or.inr ⟨rfl,
            Or.inl ⟨depth, e1, c1, m1, rfl, hbr, rfl, hc2, hm2⟩⟩
      | ok m2 c2 => simp [hbr] at h

/-! ## `nullValue` and `boolValue` -/

def nullValueRun
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (m : Mem) (e : EncoderState) : SourceOutcome EncoderState :=
  match appendSliceM ensure m e.buf [0x6E, 0x75, 0x6C, 0x6C] with
  | some (m', b') => .ok ({ e with buf := b' }) m'
  | none => .error .noMemory m

theorem nullValue_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {e : EncoderState} {m' : Mem} {e' : EncoderState} {bs : List UInt8}
    (hwf : m.WF) (hb : BufferWellFormed m e.buf) (hbw : BufferHeapWidth e.buf)
    (hbytes : BufferBytes m e.buf bs)
    (hneed : e.buf.len + 4 < 2 ^ 64)
    (hEnsure : BufferEnsureFullTarget ensure)
    (h : nullValueRun ensure m e = .ok e' m') :
    BufferBytes m' e'.buf (bs ++ [0x6E, 0x75, 0x6C, 0x6C]) ∧
      e'.buf.len = e.buf.len + 4 ∧ e'.opts = e.opts ∧
      e'.guard = e.guard ∧ e'.kinds = e.kinds ∧ e'.hasItems = e.hasItems := by
  unfold nullValueRun at h
  cases ha : appendSliceM ensure m e.buf [0x6E, 0x75, 0x6C, 0x6C] with
  | none => simp [ha] at h
  | some r =>
      obtain ⟨m1, b1⟩ := r
      simp only [ha] at h
      cases h
      obtain ⟨hbytes', hlen'⟩ :=
        appendSlice_spec (s := [0x6E, 0x75, 0x6C, 0x6C]) ensure hwf hb hbw hbytes
          (by simpa using hneed) hEnsure ha
      exact ⟨hbytes', hlen', rfl, rfl, rfl, rfl⟩

theorem nullValue_error_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {e : EncoderState} {err : SourceError} {m' : Mem}
    (h : nullValueRun ensure m e = .error err m') :
    err = .noMemory ∧ m' = m := by
  unfold nullValueRun at h
  cases ha : appendSliceM ensure m e.buf [0x6E, 0x75, 0x6C, 0x6C] with
  | none =>
      simp only [ha] at h
      injection h with he hm
      exact ⟨he.symm, hm.symm⟩
  | some r => simp [ha] at h

def boolValueRun
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (m : Mem) (e : EncoderState) (value : Bool) : SourceOutcome EncoderState :=
  match appendSliceM ensure m e.buf (boolSpelling value) with
  | some (m', b') => .ok ({ e with buf := b' }) m'
  | none => .error .noMemory m

theorem boolValue_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {e : EncoderState} {value : Bool} {m' : Mem} {e' : EncoderState}
    {bs : List UInt8}
    (hwf : m.WF) (hb : BufferWellFormed m e.buf) (hbw : BufferHeapWidth e.buf)
    (hbytes : BufferBytes m e.buf bs)
    (hneed : e.buf.len + (boolSpelling value).length < 2 ^ 64)
    (hEnsure : BufferEnsureFullTarget ensure)
    (h : boolValueRun ensure m e value = .ok e' m') :
    BufferBytes m' e'.buf (bs ++ boolSpelling value) ∧
      e'.buf.len = e.buf.len + (boolSpelling value).length ∧
      e'.opts = e.opts ∧ e'.guard = e.guard ∧ e'.kinds = e.kinds ∧
      e'.hasItems = e.hasItems := by
  unfold boolValueRun at h
  cases ha : appendSliceM ensure m e.buf (boolSpelling value) with
  | none => simp [ha] at h
  | some r =>
      obtain ⟨m1, b1⟩ := r
      simp only [ha] at h
      cases h
      obtain ⟨hbytes', hlen'⟩ :=
        appendSlice_spec ensure hwf hb hbw hbytes hneed hEnsure ha
      exact ⟨hbytes', hlen', rfl, rfl, rfl, rfl⟩

theorem boolValue_error_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {e : EncoderState} {value : Bool} {err : SourceError} {m' : Mem}
    (h : boolValueRun ensure m e value = .error err m') :
    err = .noMemory ∧ m' = m := by
  unfold boolValueRun at h
  cases ha : appendSliceM ensure m e.buf (boolSpelling value) with
  | none =>
      simp only [ha] at h
      injection h with he hm
      exact ⟨he.symm, hm.symm⟩
  | some r => simp [ha] at h

#print axioms encoderTail_digests_shape
#print axioms encoderDeinit_obligation
#print axioms top_spec
#print axioms cursorStep_ok_eq
#print axioms actionOutcome_error_eq
#print axioms refillTail_ok_refillM
#print axioms refillTail_fail_shape
#print axioms refillTail_spec
#print axioms putByteTail_ok_putByteM
#print axioms putByteTail_spec
#print axioms indentLoopFuel_spec
#print axioms putNewlineIndent_spec
#print axioms writeByteTail_fail_shape
#print axioms writeByteTail_spec
#print axioms applyIndent_spec
#print axioms bracketByte_spec
#print axioms finishRefill_spec
#print axioms closeTail_spec
#print axioms closeTail_error_spec
#print axioms close_spec
#print axioms close_error_spec
#print axioms endAt_error_spec
#print axioms beginAt_spec
#print axioms beginAt_error_spec
#print axioms endAt_spec
#print axioms nullValue_spec
#print axioms nullValue_error_spec
#print axioms boolValue_spec
#print axioms boolValue_error_spec

end Zigolean.Theory.ZigSubset.Encoder
