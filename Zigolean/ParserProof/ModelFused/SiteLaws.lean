/-
# Refusal-site laws of the fused parser

The four L1-20/L1-21 offset statements: a refusal names an index inside the
document, a depth verdict names an opening bracket inside it, an unterminated
string is reported at its opening quote, and the whole-document UTF-8 recheck
overrides only a verdict on non-UTF-8 input.

Every site is produced by the same value recursion, so the proof is one
induction on the shared path fuel carrying a single predicate: a step result's
successful cursor is inside the document, every refusal offset is inside it, an
`unexpectedEnd` refusal is reported at a quote, a `badUtf8` refusal at the
document's end, and a depth verdict at a `{` or `[` byte.  The leaves are
discharged separately: the literal scan stops at the first absent or mismatching
byte, the number scan at the lexeme's end, and the string scan at its closing
quote, an escape, or the document's end.
-/
import Zigolean.ParserProof.ModelFused.CoreContracts
import Zigolean.ParserProof.ModelFused.Utf8Window
import LeanLLVM.JSON.Scan

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Zigolean.ParserProof.ModelFused

open LeanLLVM.JSON

/-! ## Lookup and whitespace arithmetic -/

/-- A lookup that found a byte is inside the document. -/
private theorem site_get_lt {bs : Bytes} {i : Nat} {b : UInt8} (h : bs[i]? = some b) :
    i < bs.length :=
  (ByteString.getElem?_eq_some_iff.mp h).1

/-- In-range form of `site_get_lt`. -/
private theorem site_get_le {bs : Bytes} {i : Nat} {b : UInt8} (h : bs[i]? = some b) :
    i ≤ bs.length :=
  Nat.le_of_lt (site_get_lt h)

/-- A lookup that found nothing is at or past the document's end. -/
private theorem site_none_ge {bs : Bytes} {i : Nat} (h : bs[i]? = none) :
    bs.length ≤ i :=
  ge_of_getElem?_eq_none h

/-- The whitespace skip of an in-range cursor stays inside the document. -/
private theorem site_skip_le {bs : Bytes} {i : Nat} (h : i ≤ bs.length) :
    skipFrom bs i ≤ bs.length :=
  skipFrom_le_length bs i h

/-! ## The site predicate -/

/-- The binding and site facts a step result owes.  They mention only the
`done`, `bad` and `depth` constructors, so one predicate covers the value
recursion, its two tails, and every leaf. -/
private structure StepSite (bs : Bytes) {α : Type} (nextOf : α → Nat) (s : Step α) : Prop where
  /-- A successful result's cursor is inside the document. -/
  done_le : ∀ a : α, s = .done a → nextOf a ≤ bs.length
  /-- Every refusal offset is inside the document. -/
  bad_le : ∀ r : Refusal, s = .bad r → r.offset ≤ bs.length
  /-- An unterminated-string refusal is reported at a quote. -/
  bad_end : ∀ r : Refusal, s = .bad r → r.reason = .unexpectedEnd →
    bs[r.offset]? = some 0x22
  /-- A `badUtf8` refusal is reported at the document's end. -/
  bad_utf8 : ∀ r : Refusal, s = .bad r → r.reason = .badUtf8 → r.offset = bs.length
  /-- Under strict UTF-8 the step reports no `badUtf8` refusal. -/
  bad_utf8_strict : ∀ r : Refusal, s = .bad r → strictUtf8 bs = true → r.reason ≠ .badUtf8
  /-- A parse refusal is never trailing data. -/
  bad_trail : ∀ r : Refusal, s = .bad r → r.reason ≠ .trailingData
  /-- A depth verdict is reported at an opening bracket inside the document. -/
  depth_site : ∀ o : Nat, s = .depth o →
    o < bs.length ∧ (bs[o]? = some 0x5B ∨ bs[o]? = some 0x7B)

private theorem stepSite_done {bs : Bytes} {α : Type} {nextOf : α → Nat} {a : α}
    (h : nextOf a ≤ bs.length) : StepSite bs nextOf (.done a) where
  done_le a' ha := by cases ha; exact h
  bad_le _ hr := by cases hr
  bad_end _ hr := by cases hr
  bad_utf8 _ hr := by cases hr
  bad_utf8_strict _ hr := by cases hr
  bad_trail _ hr := by cases hr
  depth_site _ ho := by cases ho

private theorem stepSite_bad {bs : Bytes} {α : Type} {nextOf : α → Nat} {r : Refusal}
    (hle : r.offset ≤ bs.length)
    (hend : r.reason = .unexpectedEnd → bs[r.offset]? = some 0x22)
    (hutf : r.reason = .badUtf8 → r.offset = bs.length)
    (hstrict : strictUtf8 bs = true → r.reason ≠ .badUtf8)
    (htrail : r.reason ≠ .trailingData) :
    StepSite bs nextOf (.bad r) where
  done_le _ ha := by cases ha
  bad_le r' hr := by cases hr; exact hle
  bad_end r' hr := by cases hr; exact hend
  bad_utf8 r' hr := by cases hr; exact hutf
  bad_utf8_strict r' hr := by cases hr; exact hstrict
  bad_trail r' hr := by cases hr; exact htrail
  depth_site _ ho := by cases ho

private theorem stepSite_depth {bs : Bytes} {α : Type} {nextOf : α → Nat} {o : Nat}
    (hlt : o < bs.length) (hb : bs[o]? = some 0x5B ∨ bs[o]? = some 0x7B) :
    StepSite bs nextOf (.depth o) where
  done_le _ ha := by cases ha
  bad_le _ hr := by cases hr
  bad_end _ hr := by cases hr
  bad_utf8 _ hr := by cases hr
  bad_utf8_strict _ hr := by cases hr
  bad_trail _ hr := by cases hr
  depth_site o' ho := by cases ho; exact ⟨hlt, hb⟩

private theorem stepSite_exhausted {bs : Bytes} {α : Type} {nextOf : α → Nat} :
    StepSite bs nextOf (.exhausted) where
  done_le _ ha := by cases ha
  bad_le _ hr := by cases hr
  bad_end _ hr := by cases hr
  bad_utf8 _ hr := by cases hr
  bad_utf8_strict _ hr := by cases hr
  bad_trail _ hr := by cases hr
  depth_site _ ho := by cases ho

/-- The three refusal facts a `bad` result owes, as one package. -/
private theorem StepSite.bad_pack {bs : Bytes} {α : Type} {nextOf : α → Nat}
    {s : Step α} (h : StepSite bs nextOf s) {r : Refusal} (hr : s = .bad r) :
    r.offset ≤ bs.length ∧
      (r.reason = .unexpectedEnd → bs[r.offset]? = some 0x22) ∧
      (r.reason = .badUtf8 → r.offset = bs.length) :=
  ⟨h.bad_le r hr, h.bad_end r hr, h.bad_utf8 r hr⟩

/-- A leaf's refusal facts: offsets inside the document, `unexpectedEnd` at `q`,
and `badUtf8` at the document's end. -/
private def BadOK (bs : Bytes) (q : Nat) {α : Type} (s : Step α) : Prop :=
  (∀ r : Refusal, s = .bad r → r.offset ≤ bs.length) ∧
  (∀ r : Refusal, s = .bad r → r.reason = .unexpectedEnd → r.offset = q) ∧
  (∀ r : Refusal, s = .bad r → r.reason = .badUtf8 → r.offset = bs.length)

private theorem badOK_done {bs : Bytes} {q : Nat} {α : Type} {a : α} :
    BadOK (α := α) bs q (.done a) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro r hr <;> cases hr

private theorem badOK_bad {bs : Bytes} {q : Nat} {α : Type} {r : Refusal}
    (h1 : r.offset ≤ bs.length) (h2 : r.reason = .unexpectedEnd → r.offset = q)
    (h3 : r.reason = .badUtf8 → r.offset = bs.length) : BadOK (α := α) bs q (.bad r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r' hr; cases hr; exact h1
  · intro r' hr; cases hr; exact h2
  · intro r' hr; cases hr; exact h3

private theorem badOK_depth {bs : Bytes} {q : Nat} {α : Type} {o : Nat} :
    BadOK (α := α) bs q (.depth o) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro r hr <;> cases hr

private theorem badOK_exhausted {bs : Bytes} {q : Nat} {α : Type} :
    BadOK (α := α) bs q (.exhausted) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro r hr <;> cases hr

/-- The three fields of a `bad` result, as one package. -/
private theorem BadOK.bad_pack {bs : Bytes} {q : Nat} {α : Type} {s : Step α}
    (h : BadOK bs q s) {r : Refusal} (hr : s = .bad r) :
    r.offset ≤ bs.length ∧
      (r.reason = .unexpectedEnd → r.offset = q) ∧
      (r.reason = .badUtf8 → r.offset = bs.length) :=
  ⟨h.1 r hr, h.2.1 r hr, h.2.2 r hr⟩

/-- `Step.map` preserves a leaf's refusal facts. -/
private theorem Step.map_badOK {bs : Bytes} {q : Nat} {α β : Type} {f : α → β}
    {s : Step α} (h : BadOK bs q s) : BadOK bs q (Step.map f s) := by
  cases s with
  | done a => exact badOK_done
  | bad r => exact badOK_bad (h.1 r rfl) (h.2.1 r rfl) (h.2.2 r rfl)
  | depth o => exact badOK_depth
  | exhausted => exact badOK_exhausted

/-- `Step.map` preserves the absence of a depth verdict. -/
private theorem Step.map_ne_depth {α β : Type} (f : α → β) {s : Step α} {o : Nat}
    (h : s ≠ .depth o) : Step.map f s ≠ .depth o := by
  intro hh
  cases s with
  | done a => simp [Step.map] at hh
  | bad r => simp [Step.map] at hh
  | depth o' => exact h (by simpa [Step.map] using hh)
  | exhausted => simp [Step.map] at hh

/-- `Step.map` preserves a refusal other than a given one. -/
private theorem Step.map_ne_bad {α β : Type} (f : α → β) {s : Step α} {r : Refusal}
    (h : s ≠ .bad r) : Step.map f s ≠ .bad r := by
  intro hh
  cases s with
  | done a => simp [Step.map] at hh
  | bad r' => exact h (by simpa [Step.map] using hh)
  | depth o' => simp [Step.map] at hh
  | exhausted => simp [Step.map] at hh

/-! ## The literal leaf -/

/-- The literal scan's failure index is the first absent or mismatching byte, so
it lies inside the document, and a scan that consumed the whole pattern ends at
or before the document's end. -/
private theorem literalCheck_bound (bs : Bytes) (start : Nat) :
    ∀ (e : Nat) (text : List UInt8), start + e ≤ bs.length →
      (∀ off, literalCheck bs start e text = some off → off ≤ bs.length) ∧
      (literalCheck bs start e text = none → start + e + text.length ≤ bs.length) := by
  intro e text
  induction text generalizing e with
  | nil =>
      intro hb
      refine ⟨?_, ?_⟩
      · intro off h
        unfold literalCheck at h
        cases h
      · intro _
        simpa using hb
  | cons b t ih =>
      intro hb
      refine ⟨?_, ?_⟩
      · intro off h
        unfold literalCheck at h
        split at h
        · rename_i _o c hsome
          split at h
          · exact (ih (e + 1) (by have := site_get_lt hsome; omega)).1 off h
          · injection h with hoff
            rw [← hoff]
            exact Nat.le_of_lt (site_get_lt hsome)
        · rename_i _o hnone
          injection h with hoff
          rw [← hoff]
          omega
      · intro hn
        unfold literalCheck at hn
        split at hn
        · rename_i _o c hsome
          split at hn
          · have hrec := (ih (e + 1) (by have := site_get_lt hsome; omega)).2 hn
            simp only [List.length_cons]
            omega
          · cases hn
        · cases hn

/-- A literal word's result owes the site facts. -/
private theorem literalWord_site (bs : Bytes) (start : Nat) (text : List UInt8)
    (v : Value) (hne : text ≠ []) (hi : start ≤ bs.length) (s : Step (Parsed start))
    (h : literalWord bs start text v hne = s) :
    StepSite bs (fun p : Parsed start => p.next) s := by
  unfold literalWord at h
  split at h
  · -- a mismatching or absent byte
    rw [← h]
    refine stepSite_bad ?_ (fun he => by cases he) (fun he => by cases he)
      (fun _ he => by cases he) (fun he => by cases he)
    exact (literalCheck_bound bs start 0 text hi).1 _ (by assumption)
  · split at h
    · split at h
      · -- the run ends at the word
        rw [← h]
        exact stepSite_done (show start + text.length ≤ bs.length from by
          have := (literalCheck_bound bs start 0 text hi).2 (by assumption)
          omega)
      · rw [← h]
        refine stepSite_bad (show start + text.length ≤ bs.length from by
          have := (literalCheck_bound bs start 0 text hi).2 (by assumption)
          omega) (fun he => by cases he) (fun he => by cases he)
          (fun _ he => by cases he) (fun he => by cases he)
    · -- the document ends at the word
      rw [← h]
      refine stepSite_done ?_
      have hb := (literalCheck_bound bs start 0 text hi).2 (by assumption)
      have hnone : bs[start + text.length]? = none := by assumption
      have := site_none_ge hnone
      show start + text.length ≤ bs.length
      omega

/-- The literal dispatch owes the site facts. -/
private theorem literalAt_site (bs : Bytes) (start : Nat) (hi : start ≤ bs.length)
    (s : Step (Parsed start)) (h : literalAt bs start = s) :
    StepSite bs (fun p : Parsed start => p.next) s := by
  unfold literalAt at h
  split at h
  · exact literalWord_site bs start [0x74, 0x72, 0x75, 0x65] (.bool true) (by simp) hi s h
  · exact literalWord_site bs start [0x66, 0x61, 0x6C, 0x73, 0x65] (.bool false) (by simp) hi s h
  · exact literalWord_site bs start [0x6E, 0x75, 0x6C, 0x6C] .null (by simp) hi s h
  · rw [← h]
    refine stepSite_bad hi (fun he => by cases he) (fun he => by cases he)
      (fun _ he => by cases he) (fun he => by cases he)

/-- The literal word never returns a depth verdict. -/
private theorem literalWord_ne_depth (bs : Bytes) (start : Nat) (text : List UInt8)
    (v : Value) (hne : text ≠ []) (o : Nat) :
    literalWord bs start text v hne ≠ .depth o := by
  intro h
  unfold literalWord at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
      · cases h
    · cases h

/-- The literal dispatch never returns a depth verdict. -/
private theorem literalAt_ne_depth (bs : Bytes) (start : Nat) (o : Nat) :
    literalAt bs start ≠ .depth o := by
  intro h
  unfold literalAt at h
  split at h
  · exact literalWord_ne_depth bs start [0x74, 0x72, 0x75, 0x65] (.bool true) (by simp) o h
  · exact literalWord_ne_depth bs start [0x66, 0x61, 0x6C, 0x73, 0x65] (.bool false) (by simp) o h
  · exact literalWord_ne_depth bs start [0x6E, 0x75, 0x6C, 0x6C] .null (by simp) o h
  · cases h

/-! ## The number leaf -/

/-- A run of digits is no longer than the list carrying it. -/
private theorem digitRunLen_le : ∀ l : List UInt8, digitRunLen l ≤ l.length
  | [] => by simp [digitRunLen]
  | b :: t => by
      unfold digitRunLen
      split
      · have := digitRunLen_le t
        simp only [List.length_cons]
        omega
      · simp

/-- The digit run after `k` fits the document. -/
private theorem site_digitRun_le (bs : Bytes) {k : Nat} (hk : k ≤ bs.length) :
    k + digitRunLen ((bs.drop k).toList) ≤ bs.length := by
  have h1 := digitRunLen_le ((bs.drop k).toList)
  have h2 : ((bs.drop k).toList).length = bs.length - k := by
    rw [ByteString.toList_length]
    exact ByteString.length_drop bs k
  omega

/-- A digit at a position starts a nonempty digit run. -/
private theorem site_digitRun_pos {bs : Bytes} {j0 : Nat} {c0 : UInt8}
    (hs : bs[j0]? = some c0) (hd : isDigit c0 = true) :
    0 < digitRunLen ((bs.drop j0).toList) := by
  have hdrop : bs.drop j0 = c0 +: bs.drop (j0 + 1) :=
    ByteString.drop_eq_getElem_cons hs
  have hlist : (bs.drop j0).toList = c0 :: (bs.drop (j0 + 1)).toList := by
    rw [hdrop, ByteString.toList_cons]
  rw [hlist]
  simp [digitRunLen, hd]

/-- The digit test holds for a byte between `0x31` and `0x39`. -/
private theorem site_isDigit_of_bounds {c : UInt8} (h1 : (0x31 : UInt8) ≤ c)
    (h2 : c ≤ 0x39) : isDigit c = true := by
  have h30 : (0x30 : UInt8) ≤ c := by
    have h49 : 49 ≤ c.toNat :=
      (UInt8.ofNat_le_iff (n := c) (m := 49) (by decide)).mp h1
    have h48 : 48 ≤ c.toNat := by omega
    exact (UInt8.ofNat_le_iff (n := c) (m := 48) (by decide)).mpr h48
  simp [isDigit, h30, h2]

/-- A finished number lexeme owes the site facts. -/
private theorem numberDone_site (bs : Bytes) (start j : Nat) (hp : start < j)
    (hj : j ≤ bs.length) (s : Step (Parsed start))
    (h : numberDone bs start j hp = s) :
    StepSite bs (fun p : Parsed start => p.next) s := by
  unfold numberDone at h
  split at h
  · rename_i _o b hb
    split at h
    · rw [← h]
      exact stepSite_done hj
    · rw [← h]
      refine stepSite_bad hj (fun he => by cases he) (fun he => by cases he)
        (fun _ he => by cases he) (fun he => by cases he)
  · rename_i _o hnone
    rw [← h]
    refine stepSite_done ?_
    have := site_none_ge hnone
    omega

/-- The exponent tail owes the site facts. -/
private theorem numberFinishExp_site (bs : Bytes) (start j : Nat) (hp : start < j)
    (hj : j ≤ bs.length) (s : Step (Parsed start))
    (h : numberFinishExp bs start j hp = s) :
    StepSite bs (fun p : Parsed start => p.next) s := by
  unfold numberFinishExp at h
  split at h
  · rename_i _o e hsome
    have hjlt : j < bs.length := site_get_lt hsome
    split at h
    · -- an exponent follows
      dsimp only at h
      by_cases hsign : (bs[j + 1]? = some 0x2B ∨ bs[j + 1]? = some 0x2D)
      · simp only [if_pos hsign] at h
        have hj1 : j + 1 < bs.length := by
          rcases hsign with hplus | hminus
          · exact site_get_lt hplus
          · exact site_get_lt hminus
        split at h
        · rename_i _o b hb
          split at h
          · exact numberDone_site bs start (j + 1 + 1 + digitRunLen ((bs.drop (j + 1 + 1)).toList))
              (by omega) (site_digitRun_le bs (by omega)) s h
          · rw [← h]
            refine stepSite_bad (show j + 1 + 1 ≤ bs.length from by omega)
              (fun he => by cases he) (fun he => by cases he)
              (fun _ he => by cases he) (fun he => by cases he)
        · rename_i _o hnone
          rw [← h]
          refine stepSite_bad (show j + 1 + 1 ≤ bs.length from by
              have := site_none_ge hnone; omega)
            (fun he => by cases he) (fun he => by cases he)
            (fun _ he => by cases he) (fun he => by cases he)
      · simp only [if_neg hsign] at h
        split at h
        · rename_i _o b hb
          split at h
          · exact numberDone_site bs start (j + 1 + digitRunLen ((bs.drop (j + 1)).toList))
              (by omega) (site_digitRun_le bs (by omega)) s h
          · rw [← h]
            refine stepSite_bad (show j + 1 ≤ bs.length from by omega)
              (fun he => by cases he) (fun he => by cases he)
              (fun _ he => by cases he) (fun he => by cases he)
        · rename_i _o hnone
          rw [← h]
          refine stepSite_bad (show j + 1 ≤ bs.length from by
              have := site_none_ge hnone; omega)
            (fun he => by cases he) (fun he => by cases he)
            (fun _ he => by cases he) (fun he => by cases he)
    · exact numberDone_site bs start j hp hj s h
  · rename_i _o hnone
    exact numberDone_site bs start j hp hj s h

/-- The fraction tail owes the site facts. -/
private theorem numberFinish_site (bs : Bytes) (start j : Nat) (hp : start < j)
    (hj : j ≤ bs.length) (s : Step (Parsed start))
    (h : numberFinish bs start j hp = s) :
    StepSite bs (fun p : Parsed start => p.next) s := by
  unfold numberFinish at h
  split at h
  · rename_i _o hdot
    have hjlt : j < bs.length := site_get_lt hdot
    dsimp only at h
    split at h
    · rename_i _o b hb
      split at h
      · exact numberFinishExp_site bs start (j + 1 + digitRunLen ((bs.drop (j + 1)).toList))
          (by omega) (site_digitRun_le bs (by omega)) s h
      · rw [← h]
        refine stepSite_bad (show j + 1 ≤ bs.length from by omega)
          (fun he => by cases he) (fun he => by cases he)
          (fun _ he => by cases he) (fun he => by cases he)
    · rename_i _o hnone
      rw [← h]
      refine stepSite_bad (show j + 1 ≤ bs.length from by
          have := site_none_ge hnone; omega)
        (fun he => by cases he) (fun he => by cases he)
        (fun _ he => by cases he) (fun he => by cases he)
  · rename_i _o _hne
    exact numberFinishExp_site bs start j hp hj s h

/-- The first significant byte's dispatch owes the site facts. -/
private theorem numberFirst_site (bs : Bytes) (start j0 : Nat) (c0 : UInt8)
    (hs : bs[j0]? = some c0) (hj : start ≤ j0) (s : Step (Parsed start))
    (h : numberFirst bs start j0 c0 hs hj = s) :
    StepSite bs (fun p : Parsed start => p.next) s := by
  have hj0lt : j0 < bs.length := site_get_lt hs
  unfold numberFirst at h
  split at h
  · rename_i h30
    exact numberFinish_site bs start (j0 + 1) (by omega) (by omega) s h
  · rename_i hnot30
    split at h
    · rename_i hdigit
      have hd : isDigit c0 = true := site_isDigit_of_bounds hdigit.1 hdigit.2
      have hpos : 0 < digitRunLen ((bs.drop j0).toList) := site_digitRun_pos hs hd
      exact numberFinish_site bs start (j0 + digitRunLen ((bs.drop j0).toList))
        (by omega) (site_digitRun_le bs (Nat.le_of_lt hj0lt)) s h
    · rename_i hnotdigit
      rw [← h]
      refine stepSite_bad (Nat.le_of_lt hj0lt) (fun he => by cases he) (fun he => by cases he)
        (fun _ he => by cases he) (fun he => by cases he)

/-- The number dispatch owes the site facts. -/
private theorem numberAt_site (bs : Bytes) (start : Nat) (hi : start ≤ bs.length)
    (s : Step (Parsed start)) (h : numberAt bs start = s) :
    StepSite bs (fun p : Parsed start => p.next) s := by
  unfold numberAt at h
  split at h
  · rename_i hneg
    have hlt : start < bs.length := site_get_lt hneg
    split at h
    · rename_i hnone
      rw [← h]
      refine stepSite_bad ?_ (fun he => by cases he) (fun he => by cases he)
        (fun _ he => by cases he) (fun he => by cases he)
      show start + 1 ≤ bs.length
      have := site_none_ge hnone
      omega
    · rename_i c0 hsome
      exact numberFirst_site bs start (start + 1) c0 hsome (by omega) s h
  · rename_i _hne
    split at h
    · rename_i hnone
      rw [← h]
      refine stepSite_bad hi (fun he => by cases he) (fun he => by cases he)
        (fun _ he => by cases he) (fun he => by cases he)
    · rename_i c0 hsome
      exact numberFirst_site bs start start c0 hsome (Nat.le_refl _) s h

/-- A finished number lexeme never returns a depth verdict. -/
private theorem numberDone_ne_depth (bs : Bytes) (start j : Nat) (hp : start < j)
    (o : Nat) : numberDone bs start j hp ≠ .depth o := by
  intro h
  unfold numberDone at h
  split at h
  · split at h
    · cases h
    · cases h
  · cases h

/-- The exponent tail never returns a depth verdict. -/
private theorem numberFinishExp_ne_depth (bs : Bytes) (start j : Nat) (hp : start < j)
    (o : Nat) : numberFinishExp bs start j hp ≠ .depth o := by
  intro h
  unfold numberFinishExp at h
  split at h
  · rename_i _o e hsome
    split at h
    · dsimp only at h
      by_cases hsign : (bs[j + 1]? = some 0x2B ∨ bs[j + 1]? = some 0x2D)
      · simp only [if_pos hsign] at h
        split at h
        · split at h
          · exact numberDone_ne_depth bs start _ _ o h
          · cases h
        · cases h
      · simp only [if_neg hsign] at h
        split at h
        · split at h
          · exact numberDone_ne_depth bs start _ _ o h
          · cases h
        · cases h
    · exact numberDone_ne_depth bs start j _ o h
  · exact numberDone_ne_depth bs start j _ o h

/-- The fraction tail never returns a depth verdict. -/
private theorem numberFinish_ne_depth (bs : Bytes) (start j : Nat) (hp : start < j)
    (o : Nat) : numberFinish bs start j hp ≠ .depth o := by
  intro h
  unfold numberFinish at h
  split at h
  · dsimp only at h
    split at h
    · split at h
      · exact numberFinishExp_ne_depth bs start _ _ o h
      · cases h
    · cases h
  · exact numberFinishExp_ne_depth bs start j _ o h

/-- The first-byte dispatch never returns a depth verdict. -/
private theorem numberFirst_ne_depth (bs : Bytes) (start j0 : Nat) (c0 : UInt8)
    (hs : bs[j0]? = some c0) (hj : start ≤ j0) (o : Nat) :
    numberFirst bs start j0 c0 hs hj ≠ .depth o := by
  intro h
  unfold numberFirst at h
  split at h
  · exact numberFinish_ne_depth bs start _ _ o h
  · split at h
    · dsimp only at h
      exact numberFinish_ne_depth bs start _ _ o h
    · cases h

/-- The number dispatch never returns a depth verdict. -/
private theorem numberAt_ne_depth (bs : Bytes) (start : Nat) (o : Nat) :
    numberAt bs start ≠ .depth o := by
  intro h
  unfold numberAt at h
  split at h
  · split at h
    · cases h
    · exact numberFirst_ne_depth bs start _ _ _ _ o h
  · split at h
    · cases h
    · exact numberFirst_ne_depth bs start _ _ _ _ o h

/-! ## The string leaf -/

/-- A successful close scan ends inside the scanned list. -/
private theorem findCloseFrom_lt_list : ∀ (l : List UInt8) (k r : Nat),
    findCloseFrom l k = some r → r < k + l.length := by
  have key : ∀ n, ∀ l : List UInt8, l.length = n →
      ∀ k r, findCloseFrom l k = some r → r < k + l.length := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro l hl k r h
      cases l with
      | nil => simp [findCloseFrom] at h
      | cons b t =>
        by_cases hqb : b = 0x22
        · unfold findCloseFrom at h
          simp [hqb] at h
          have hr : r = k := h.symm
          subst hr
          simp
        · by_cases hbs : b = 0x5C
          · cases t with
            | nil =>
                unfold findCloseFrom at h
                simp [hqb, hbs] at h
            | cons x t' =>
                unfold findCloseFrom at h
                simp [hqb, hbs] at h
                have hlt : t'.length < n := by simp only [List.length_cons] at hl; omega
                have h' := ih t'.length hlt t' rfl (k + 2) r h
                simp only [List.length_cons]
                omega
          · unfold findCloseFrom at h
            simp [hqb, hbs] at h
            have hlt : t.length < n := by simp only [List.length_cons] at hl; omega
            have h' := ih t.length hlt t rfl (k + 1) r h
            simp only [List.length_cons]
            omega
  intro l k r h
  exact key l.length l rfl k r h

/-- A successful close scan ends before the document's end, for a cursor inside
the document. -/
private theorem findClose_lt {bs : Bytes} {q close : Nat}
    (h : findClose bs q = some close) (hq : q + 1 ≤ bs.length) :
    close < bs.length := by
  have h' : findCloseFrom (bs.drop (q + 1)).toList (q + 1) = some close := by
    simpa [findClose] using h
  have hlt := findCloseFrom_lt_list (bs.drop (q + 1)).toList (q + 1) close h'
  have hlen : ((bs.drop (q + 1)).toList).length = bs.length - (q + 1) := by
    rw [ByteString.toList_length]
    exact ByteString.length_drop bs (q + 1)
  omega

/-- A body noncharacter's index is before the body's end. -/
private theorem bodyNonchar_lt (bs : Bytes) (lo to : Nat) (k : Nat)
    (h : bodyNonchar bs lo to = some k) : k < to := by
  unfold bodyNonchar at h
  dsimp only at h
  split at h
  · rename_i hnc
    injection h with hk
    rw [← hk]
    have hdef :
        Zigolean.ParserProof.StringBytes.twBodyScan
            (((bs.drop lo).take (to - lo)).toList.map UInt8.toNat) =
          Zigolean.ParserProof.StringBytes.twScanFrom
            (((bs.drop lo).take (to - lo)).toList.map UInt8.toNat) 0 false 0 := rfl
    rw [hdef] at hnc ⊢
    have hbnd := Zigolean.ParserProof.StringBytes.twScanFrom_bounds
      (((bs.drop lo).take (to - lo)).toList.map UInt8.toNat) 0 false 0
      (by intro hf; cases hf)
    have hnclt := hbnd.1 hnc
    have hlen : (((bs.drop lo).take (to - lo)).toList.map UInt8.toNat).length ≤ to - lo := by
      simp only [List.length_map, ByteString.toList_length]
      show ((bs.drop lo).take (to - lo)).length ≤ to - lo
      rw [ByteString.length_take]
      exact Nat.min_le_left _ _
    omega
  · cases h

/-- Four hex digits owe the refusal facts. -/
private theorem hex4At_bad (bs : Bytes) (q qpos : Nat) (hq : q ≤ bs.length)
    (hqp : qpos ≤ bs.length) :
    ∀ (k cp idx : Nat) (s : Step (Nat × Nat)),
      hex4At bs q qpos k cp idx = s → BadOK bs q s := by
  intro k
  induction k with
  | zero =>
      intro cp idx s h
      unfold hex4At at h
      rw [← h]
      exact badOK_done
  | succ k ih =>
      intro cp idx s h
      unfold hex4At at h
      split at h
      · rename_i _o b hb
        split at h
        · exact ih _ _ s h
        · rw [← h]
          refine badOK_bad hqp (fun he => by cases he) (fun he => by cases he)
      · rw [← h]
        refine badOK_bad hq (fun _ => rfl) (fun he => by cases he)

/-- Low-surrogate hex digits owe the refusal facts. -/
private theorem hex4LowAt_bad (bs : Bytes) (q qpos : Nat) (hq : q ≤ bs.length)
    (hqp : qpos ≤ bs.length) :
    ∀ (k lo idx : Nat) (s : Step (Nat × Nat)),
      hex4LowAt bs q qpos k lo idx = s → BadOK bs q s := by
  intro k
  induction k with
  | zero =>
      intro lo idx s h
      unfold hex4LowAt at h
      rw [← h]
      exact badOK_done
  | succ k ih =>
      intro lo idx s h
      unfold hex4LowAt at h
      split at h
      · rename_i _o b hb
        split at h
        · exact ih _ _ s h
        · rw [← h]
          refine badOK_bad hqp (fun he => by cases he) (fun he => by cases he)
      · rw [← h]
        refine badOK_bad hq (fun _ => rfl) (fun he => by cases he)

/-- One escape owes the refusal facts. -/
private theorem escapeAt_bad (bs : Bytes) (q qpos : Nat) (e : UInt8)
    (hq : q ≤ bs.length) (hqp : qpos ≤ bs.length) (s : Step (Nat × Nat))
    (h : escapeAt bs q qpos e = s) : BadOK bs q s := by
  unfold escapeAt at h
  split at h
  · rw [← h]
    exact badOK_done
  · split at h
    · split at h
      · split at h
        · split at h
          · rw [← h]
            refine badOK_bad hqp (fun he => by cases he) (fun he => by cases he)
          · split at h
            · rw [← h]
              refine badOK_bad hq (fun _ => rfl) (fun he => by cases he)
            · split at h
              · rw [← h]
                refine badOK_bad hqp (fun he => by cases he) (fun he => by cases he)
              · split at h
                · rw [← h]
                  refine badOK_bad hq (fun _ => rfl) (fun he => by cases he)
                · split at h
                  · rw [← h]
                    refine badOK_bad hqp (fun he => by cases he) (fun he => by cases he)
                  · try dsimp only at h
                    split at h
                    · split at h
                      · try dsimp only at h
                        split at h
                        · rw [← h]
                          refine badOK_bad hqp (fun he => by cases he) (fun he => by cases he)
                        · rw [← h]
                          exact badOK_done
                      · rw [← h]
                        refine badOK_bad hqp (fun he => by cases he) (fun he => by cases he)
                    · rw [← h]
                      exact hex4LowAt_bad bs q qpos hq hqp 4 0 _ _ (by assumption)
                    · rw [← h]
                      exact badOK_depth
                    · rw [← h]
                      exact badOK_exhausted
        · split at h
          · rw [← h]
            refine badOK_bad hqp (fun he => by cases he) (fun he => by cases he)
          · rw [← h]
            exact badOK_done
      · rw [← h]
        exact hex4At_bad bs q qpos hq hqp 4 0 (qpos + 2) _ (by assumption)
      · rw [← h]
        exact badOK_depth
      · rw [← h]
        exact badOK_exhausted
    · rw [← h]
      refine badOK_bad hqp (fun he => by cases he) (fun he => by cases he)

/-- The escape decoder owes the refusal facts. -/
private theorem decodeEscapedFrom_bad (bs : Bytes) (q close : Nat) (hq : q ≤ bs.length)
    (hc : close ≤ bs.length) :
    ∀ (i fuel : Nat) (s : Step (List Nat)),
      decodeEscapedFrom bs q close i fuel = s → BadOK bs q s := by
  intro i fuel
  induction fuel generalizing i with
  | zero =>
      intro s h
      unfold decodeEscapedFrom at h
      split at h
      · rw [← h]
        exact badOK_done
      · rw [← h]
        refine badOK_bad hq (fun _ => rfl) (fun he => by cases he)
  | succ fuel ih =>
      intro s h
      unfold decodeEscapedFrom at h
      split at h
      · rw [← h]
        exact badOK_done
      · split at h
        · rw [← h]
          refine badOK_bad hq (fun _ => rfl) (fun he => by cases he)
        · split at h
          · rw [← h]
            refine badOK_bad (show i ≤ bs.length from by omega)
              (fun he => by cases he) (fun he => by cases he)
          · split at h
            · split at h
              · rw [← h]
                refine badOK_bad hq (fun _ => rfl) (fun he => by cases he)
              · split at h
                · rw [← h]
                  refine Step.map_badOK ?_
                  exact ih _ _ rfl
                · rename_i _st r hr
                  rw [← h]
                  rcases (escapeAt_bad bs q i _ hq (by omega) (.bad r) hr).bad_pack rfl with
                    ⟨h1, h2, h3⟩
                  exact badOK_bad h1 h2 h3
                · rw [← h]
                  exact badOK_depth
                · rw [← h]
                  exact badOK_exhausted
            · split at h
              · rw [← h]
                refine Step.map_badOK ?_
                exact ih (i + 1) _ rfl
              · split at h
                · rw [← h]
                  refine Step.map_badOK ?_
                  exact ih _ _ rfl
                · rw [← h]
                  refine badOK_bad (Nat.le_refl _) (fun he => by cases he) (fun _ => rfl)

/-- The escape decoder with the body policy owes the refusal facts. -/
private theorem decodeEscaped_bad (bs : Bytes) (q bodyStart close : Nat)
    (hq : q ≤ bs.length) (hc : close ≤ bs.length) (s : Step (List Nat))
    (h : decodeEscaped bs q bodyStart close = s) : BadOK bs q s := by
  unfold decodeEscaped at h
  split at h
  · split at h
    · rw [← h]
      refine badOK_bad ?_ (fun he => by cases he) (fun he => by cases he)
      exact Nat.le_trans (Nat.le_of_lt (bodyNonchar_lt bs bodyStart close _ (by assumption))) hc
    · rw [← h]
      exact badOK_done
  · rename_i _st r hr
    rw [← h]
    exact decodeEscapedFrom_bad bs q close hq hc bodyStart (close - bodyStart) _ hr
  · rw [← h]
    exact badOK_depth
  · rw [← h]
    exact badOK_exhausted

/-- The four hex digits never return a depth verdict. -/
private theorem hex4At_ne_depth (bs : Bytes) (q qpos : Nat) (o : Nat) :
    ∀ (k cp idx : Nat), hex4At bs q qpos k cp idx ≠ .depth o := by
  intro k
  induction k with
  | zero =>
      intro cp idx h
      unfold hex4At at h
      cases h
  | succ k ih =>
      intro cp idx h
      unfold hex4At at h
      split at h
      · split at h
        · exact ih _ _ h
        · cases h
      · cases h

/-- The low-surrogate hex digits never return a depth verdict. -/
private theorem hex4LowAt_ne_depth (bs : Bytes) (q qpos : Nat) (o : Nat) :
    ∀ (k lo idx : Nat), hex4LowAt bs q qpos k lo idx ≠ .depth o := by
  intro k
  induction k with
  | zero =>
      intro lo idx h
      unfold hex4LowAt at h
      cases h
  | succ k ih =>
      intro lo idx h
      unfold hex4LowAt at h
      split at h
      · split at h
        · exact ih _ _ h
        · cases h
      · cases h

/-- One escape never returns a depth verdict. -/
private theorem escapeAt_ne_depth (bs : Bytes) (q qpos : Nat) (e : UInt8) (o : Nat) :
    escapeAt bs q qpos e ≠ .depth o := by
  intro h
  unfold escapeAt at h
  split at h
  · cases h
  · split at h
    · split at h
      · split at h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · split at h
                · cases h
                · split at h
                  · cases h
                  · try dsimp only at h
                    split at h
                    · split at h
                      · try dsimp only at h
                        split at h
                        · cases h
                        · cases h
                      · cases h
                    · cases h
                    · exact absurd (by assumption) (hex4LowAt_ne_depth bs q qpos _ 4 0 _)
                    · cases h
        · split at h
          · cases h
          · cases h
      · cases h
      · exact absurd (by assumption) (hex4At_ne_depth bs q qpos _ 4 0 (qpos + 2))
      · cases h
    · cases h

/-- The escape decoder never returns a depth verdict. -/
private theorem decodeEscapedFrom_ne_depth (bs : Bytes) (q close : Nat) (o : Nat) :
    ∀ (i fuel : Nat), decodeEscapedFrom bs q close i fuel ≠ .depth o := by
  intro i fuel
  induction fuel generalizing i with
  | zero =>
      intro h
      unfold decodeEscapedFrom at h
      split at h
      · cases h
      · cases h
  | succ fuel ih =>
      intro h
      unfold decodeEscapedFrom at h
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · split at h
              · cases h
              · split at h
                · exact Step.map_ne_depth _ (ih _) h
                · cases h
                · exact absurd (by assumption) (escapeAt_ne_depth bs q i _ _)
                · cases h
            · split at h
              · exact Step.map_ne_depth _ (ih (i + 1)) h
              · split at h
                · exact Step.map_ne_depth _ (ih _) h
                · cases h

/-- The escape decoder with the body policy never returns a depth verdict. -/
private theorem decodeEscaped_ne_depth (bs : Bytes) (q bodyStart close : Nat) (o : Nat) :
    decodeEscaped bs q bodyStart close ≠ .depth o := by
  intro h
  unfold decodeEscaped at h
  split at h
  · split at h
    · cases h
    · cases h
  · cases h
  · rename_i _st o' hd
    exact absurd hd (decodeEscapedFrom_ne_depth bs q close o' bodyStart (close - bodyStart))
  · cases h

/-- The four hex digits never report trailing data. -/
private theorem hex4At_ne_trailing (bs : Bytes) (q qpos o : Nat) :
    ∀ (k cp idx : Nat), hex4At bs q qpos k cp idx ≠ .bad ⟨.trailingData, o⟩ := by
  intro k
  induction k with
  | zero =>
      intro cp idx h
      unfold hex4At at h
      cases h
  | succ k ih =>
      intro cp idx h
      unfold hex4At at h
      split at h
      · split at h
        · exact ih _ _ h
        · cases h
      · cases h

/-- The low-surrogate hex digits never report trailing data. -/
private theorem hex4LowAt_ne_trailing (bs : Bytes) (q qpos o : Nat) :
    ∀ (k lo idx : Nat), hex4LowAt bs q qpos k lo idx ≠ .bad ⟨.trailingData, o⟩ := by
  intro k
  induction k with
  | zero =>
      intro lo idx h
      unfold hex4LowAt at h
      cases h
  | succ k ih =>
      intro lo idx h
      unfold hex4LowAt at h
      split at h
      · split at h
        · exact ih _ _ h
        · cases h
      · cases h

/-- One escape never reports trailing data. -/
private theorem escapeAt_ne_trailing (bs : Bytes) (q qpos : Nat) (e : UInt8) (o : Nat) :
    escapeAt bs q qpos e ≠ .bad ⟨.trailingData, o⟩ := by
  intro h
  unfold escapeAt at h
  split at h
  · cases h
  · split at h
    · split at h
      · split at h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · split at h
                · cases h
                · split at h
                  · cases h
                  · try dsimp only at h
                    split at h
                    · split at h
                      · try dsimp only at h
                        split at h
                        · cases h
                        · cases h
                      · cases h
                    · rename_i hr
                      injection h with hr'
                      subst hr'
                      exact absurd hr (hex4LowAt_ne_trailing bs q qpos o 4 0 _)
                    · cases h
                    · cases h
        · split at h
          · cases h
          · cases h
      · rename_i hr
        injection h with hr'
        subst hr'
        exact absurd hr (hex4At_ne_trailing bs q qpos o 4 0 (qpos + 2))
      · cases h
      · cases h
    · cases h

/-- The escape decoder never reports trailing data. -/
private theorem decodeEscapedFrom_ne_trailing (bs : Bytes) (q close : Nat) (o : Nat) :
    ∀ (i fuel : Nat), decodeEscapedFrom bs q close i fuel ≠ .bad ⟨.trailingData, o⟩ := by
  intro i fuel
  induction fuel generalizing i with
  | zero =>
      intro h
      unfold decodeEscapedFrom at h
      split at h
      · cases h
      · cases h
  | succ fuel ih =>
      intro h
      unfold decodeEscapedFrom at h
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · split at h
              · cases h
              · split at h
                · exact Step.map_ne_bad _ (ih _) h
                · rename_i hr
                  injection h with hr'
                  subst hr'
                  exact absurd hr (escapeAt_ne_trailing bs q i _ o)
                · cases h
                · cases h
            · split at h
              · exact Step.map_ne_bad _ (ih (i + 1)) h
              · split at h
                · exact Step.map_ne_bad _ (ih _) h
                · cases h

/-- The escape decoder with the body policy never reports trailing data. -/
private theorem decodeEscaped_ne_trailing (bs : Bytes) (q bodyStart close : Nat) (o : Nat) :
    decodeEscaped bs q bodyStart close ≠ .bad ⟨.trailingData, o⟩ := by
  intro h
  unfold decodeEscaped at h
  split at h
  · split at h
    · cases h
    · cases h
  · rename_i hr
    injection h with hr'
    subst hr'
    exact absurd hr (decodeEscapedFrom_ne_trailing bs q close o bodyStart (close - bodyStart))
  · cases h
  · cases h

/-- The string leaf owes the site facts. -/
private theorem stringAt_site (bs : Bytes) (q : Nat) (hq : bs[q]? = some 0x22)
    (s : Step (Parsed q)) (h : stringAt bs q = s) :
    StepSite bs (fun p : Parsed q => p.next) s := by
  have hqle : q ≤ bs.length := site_get_le hq
  have hqlt : q < bs.length := site_get_lt hq
  unfold stringAt at h
  split at h
  · rw [← h]
    refine stepSite_bad hqle (fun _ => hq) (fun he => by cases he)
      (fun _ he => by cases he) (fun he => by cases he)
  · rename_i close hclose
    dsimp only at h
    have hcl : close < bs.length := findClose_lt hclose (by omega)
    have hcq : bs[close]? = some 0x22 := findClose_get_quote hclose
    split at h
    · split at h
      · rw [← h]
        exact stepSite_done (show close + 1 ≤ bs.length from by omega)
      · rename_i _st r hr
        rw [← h]
        rcases (decodeEscaped_bad bs q (q + 1) close hqle (Nat.le_of_lt hcl) _ hr).bad_pack
          rfl with ⟨h1, h2, h3⟩
        refine stepSite_bad h1 ?_ h3 ?_ ?_
        · intro he
          rw [h2 he]
          exact hq
        · intro hs he
          refine decodeEscaped_ne_badUtf8 hs hq hcq r.offset ?_
          cases r with
          | mk reason off =>
            cases he
            exact hr
        · intro ht
          refine decodeEscaped_ne_trailing bs q (q + 1) close r.offset ?_
          cases r with
          | mk reason off =>
            cases ht
            exact hr
      · exact absurd (by assumption) (decodeEscaped_ne_depth bs q (q + 1) close _)
      · rw [← h]
        exact stepSite_exhausted
    · split at h
      · rename_i hdn
        rw [← h]
        refine stepSite_bad (Nat.le_refl _) (fun he => by cases he) (fun _ => rfl)
          (fun hs he => (decodeBody_ne_none_of_strictUtf8_quote hs hq hcq) hdn)
          (fun he => by cases he)
      · split at h
        · rw [← h]
          refine stepSite_bad ?_ (fun he => by cases he) (fun he => by cases he)
            (fun _ he => by cases he) (fun he => by cases he)
          exact Nat.le_trans (Nat.le_of_lt (bodyNonchar_lt bs (q + 1) close _ (by assumption)))
            (Nat.le_of_lt hcl)
        · rw [← h]
          exact stepSite_done (show close + 1 ≤ bs.length from by omega)

/-- The string leaf never returns a depth verdict. -/
private theorem stringAt_ne_depth (bs : Bytes) (q : Nat) (o : Nat) :
    stringAt bs q ≠ .depth o := by
  intro h
  unfold stringAt at h
  split at h
  · cases h
  · rename_i close hclose
    dsimp only at h
    split at h
    · split at h
      · cases h
      · cases h
      · exact absurd (by assumption) (decodeEscaped_ne_depth bs q (q + 1) close _)
      · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h

/-! ## The value recursion, one fuel at a time -/

/-- The site facts at a fixed fuel, for the value recursion and its two tails. -/
private def SiteAt (bs : Bytes) (fuel : Nat) : Prop :=
  (∀ (i d : Nat), i ≤ bs.length → ∀ s : Step (Parsed i),
      parseValue bs i d fuel = s → StepSite bs (fun p : Parsed i => p.next) s) ∧
  (∀ (i d : Nat), i ≤ bs.length → ∀ s : Step (ElemsTail i),
      parseElemsTail bs i d fuel = s → StepSite bs (fun t : ElemsTail i => t.next) s) ∧
  (∀ (i d : Nat), i ≤ bs.length → ∀ s : Step (MembersTail i),
      parseMembersTail bs i d fuel = s → StepSite bs (fun t : MembersTail i => t.next) s)

/-- The sites at every fuel.  Strong induction on the shared path fuel: a value
spends one unit on its tail, and a tail spends one on its value or on itself. -/
private theorem siteAt_all (bs : Bytes) : ∀ fuel : Nat, SiteAt bs fuel := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | _ fuel ih =>
    rcases fuel with _ | f
    · refine ⟨?_, ?_, ?_⟩
      · intro i d hi s h
        simp only [parseValue] at h
        rw [← h]
        exact stepSite_exhausted
      · intro i d hi s h
        simp only [parseElemsTail] at h
        rw [← h]
        exact stepSite_exhausted
      · intro i d hi s h
        simp only [parseMembersTail] at h
        rw [← h]
        exact stepSite_exhausted
    · obtain ⟨ihv, ihe, ihm⟩ := ih f (by omega)
      refine ⟨?_, ?_, ?_⟩
      · -- one value at `f + 1`
        intro i d hi s h
        simp only [parseValue] at h
        split at h
        · -- an absent byte
          rename_i _o hb
          rw [← h]
          refine stepSite_bad ?_ (fun he => by cases he) (fun he => by cases he)
            (fun _ he => by cases he) (fun he => by cases he)
          show i ≤ bs.length
          have := site_none_ge hb
          omega
        · -- `{`
          rename_i _o hb
          split at h
          · rw [← h]
            exact stepSite_depth (site_get_lt hb) (Or.inr hb)
          · split at h
            · rename_i _o2 hclose
              rw [← h]
              exact stepSite_done (show skipFrom bs (i + 1) + 1 ≤ bs.length from by
                have := site_get_lt hclose; omega)
            · rename_i _o2 _hne
              have hilt : i < bs.length := site_get_lt hb
              have hskip : skipFrom bs (i + 1) ≤ bs.length := site_skip_le (by omega)
              split at h
              · rename_i _st t ht
                rw [← h]
                exact stepSite_done
                  ((ihm (skipFrom bs (i + 1)) (d + 1) hskip (.done t) ht).done_le t rfl)
              · rename_i _st r hr
                rw [← h]
                rcases (ihm (skipFrom bs (i + 1)) (d + 1) hskip (.bad r) hr).bad_pack rfl with
                  ⟨h1, h2, h3⟩
                exact stepSite_bad h1 h2 h3
                  ((ihm (skipFrom bs (i + 1)) (d + 1) hskip (.bad r) hr).bad_utf8_strict r rfl)
                  ((ihm (skipFrom bs (i + 1)) (d + 1) hskip (.bad r) hr).bad_trail r rfl)
              · rename_i _st o ho
                rw [← h]
                have hsite := ihm (skipFrom bs (i + 1)) (d + 1) hskip (.depth o) ho
                exact stepSite_depth (hsite.depth_site o rfl).1 (hsite.depth_site o rfl).2
              · rw [← h]
                exact stepSite_exhausted
        · -- `[`
          rename_i _o hb
          split at h
          · rw [← h]
            exact stepSite_depth (site_get_lt hb) (Or.inl hb)
          · split at h
            · rename_i _o2 hclose
              rw [← h]
              exact stepSite_done (show skipFrom bs (i + 1) + 1 ≤ bs.length from by
                have := site_get_lt hclose; omega)
            · rename_i _o2 _hne
              have hilt : i < bs.length := site_get_lt hb
              have hskip : skipFrom bs (i + 1) ≤ bs.length := site_skip_le (by omega)
              split at h
              · rename_i _st t ht
                rw [← h]
                exact stepSite_done
                  ((ihe (skipFrom bs (i + 1)) (d + 1) hskip (.done t) ht).done_le t rfl)
              · rename_i _st r hr
                rw [← h]
                rcases (ihe (skipFrom bs (i + 1)) (d + 1) hskip (.bad r) hr).bad_pack rfl with
                  ⟨h1, h2, h3⟩
                exact stepSite_bad h1 h2 h3
                  ((ihe (skipFrom bs (i + 1)) (d + 1) hskip (.bad r) hr).bad_utf8_strict r rfl)
                  ((ihe (skipFrom bs (i + 1)) (d + 1) hskip (.bad r) hr).bad_trail r rfl)
              · rename_i _st o ho
                rw [← h]
                have hsite := ihe (skipFrom bs (i + 1)) (d + 1) hskip (.depth o) ho
                exact stepSite_depth (hsite.depth_site o rfl).1 (hsite.depth_site o rfl).2
              · rw [← h]
                exact stepSite_exhausted
        · -- `"`
          rename_i _o hb
          exact stringAt_site bs i hb s h
        · -- `-`
          rename_i _o _hb
          exact numberAt_site bs i hi s h
        · -- a digit or a literal's first byte
          rename_i _o b _hb
          split at h
          · exact numberAt_site bs i hi s h
          · split at h
            · exact literalAt_site bs i hi s h
            · rw [← h]
              refine stepSite_bad hi (fun he => by cases he) (fun he => by cases he)
                (fun _ he => by cases he) (fun he => by cases he)
      · -- one element tail at `f + 1`
        intro i d hi s h
        simp only [parseElemsTail] at h
        split at h
        · rename_i _st p hp
          have hpnext : p.next ≤ bs.length := (ihv i d hi (.done p) hp).done_le p rfl
          have hskip : skipFrom bs p.next ≤ bs.length := site_skip_le hpnext
          split at h
          · rename_i _o hclose
            rw [← h]
            exact stepSite_done (show skipFrom bs p.next + 1 ≤ bs.length from by
              have := site_get_lt hclose; omega)
          · rename_i _o hcomma
            have hskip2 : skipFrom bs (skipFrom bs p.next + 1) ≤ bs.length :=
              site_skip_le (by have := site_get_lt hcomma; omega)
            split at h
            · rename_i _st t ht
              rw [← h]
              exact stepSite_done
                ((ihe (skipFrom bs (skipFrom bs p.next + 1)) d hskip2 (.done t) ht).done_le t rfl)
            · rename_i _st r hr
              rw [← h]
              rcases (ihe (skipFrom bs (skipFrom bs p.next + 1)) d hskip2 (.bad r) hr).bad_pack rfl with
                ⟨h1, h2, h3⟩
              exact stepSite_bad h1 h2 h3
                ((ihe (skipFrom bs (skipFrom bs p.next + 1)) d hskip2 (.bad r) hr).bad_utf8_strict r rfl)
                ((ihe (skipFrom bs (skipFrom bs p.next + 1)) d hskip2 (.bad r) hr).bad_trail r rfl)
            · rename_i _st o ho
              rw [← h]
              have hsite := ihe (skipFrom bs (skipFrom bs p.next + 1)) d hskip2 (.depth o) ho
              exact stepSite_depth (hsite.depth_site o rfl).1 (hsite.depth_site o rfl).2
            · rw [← h]
              exact stepSite_exhausted
          · rename_i _o _n1 _n2
            rw [← h]
            refine stepSite_bad hskip (fun he => by cases he) (fun he => by cases he)
              (fun _ he => by cases he) (fun he => by cases he)
        · rename_i _st r hr
          rw [← h]
          rcases (ihv i d hi (.bad r) hr).bad_pack rfl with ⟨h1, h2, h3⟩
          exact stepSite_bad h1 h2 h3
            ((ihv i d hi (.bad r) hr).bad_utf8_strict r rfl)
            ((ihv i d hi (.bad r) hr).bad_trail r rfl)
        · rename_i _st o ho
          rw [← h]
          have hsite := ihv i d hi (.depth o) ho
          exact stepSite_depth (hsite.depth_site o rfl).1 (hsite.depth_site o rfl).2
        · rw [← h]
          exact stepSite_exhausted
      · -- one member tail at `f + 1`
        intro i d hi s h
        simp only [parseMembersTail] at h
        split at h
        · rename_i _o hq
          split at h
          · rename_i _st kp hkp
            have hkpnext : kp.next ≤ bs.length :=
              (stringAt_site bs i hq (.done kp) hkp).done_le kp rfl
            have hskip : skipFrom bs kp.next ≤ bs.length := site_skip_le hkpnext
            split at h
            · rename_i _v cs hval
              split at h
              · rename_i _o hcolon
                have hskip2 : skipFrom bs (skipFrom bs kp.next + 1) ≤ bs.length :=
                  site_skip_le (by have := site_get_lt hcolon; omega)
                split at h
                · rename_i _st v hv
                  have hvnext : v.next ≤ bs.length :=
                    (ihv (skipFrom bs (skipFrom bs kp.next + 1)) d hskip2 (.done v) hv).done_le v rfl
                  split at h
                  · rename_i _o hclose
                    rw [← h]
                    exact stepSite_done (show skipFrom bs v.next + 1 ≤ bs.length from by
                      have := site_get_lt hclose; omega)
                  · rename_i _o hcomma
                    have hskip3 : skipFrom bs (skipFrom bs v.next + 1) ≤ bs.length :=
                      site_skip_le (by have := site_get_lt hcomma; omega)
                    split at h
                    · rename_i _st t ht
                      rw [← h]
                      exact stepSite_done
                        ((ihm (skipFrom bs (skipFrom bs v.next + 1)) d hskip3 (.done t) ht).done_le t rfl)
                    · rename_i _st r hr
                      rw [← h]
                      rcases (ihm (skipFrom bs (skipFrom bs v.next + 1)) d hskip3
                        (.bad r) hr).bad_pack rfl with ⟨h1, h2, h3⟩
                      exact stepSite_bad h1 h2 h3
                        ((ihm (skipFrom bs (skipFrom bs v.next + 1)) d hskip3
                          (.bad r) hr).bad_utf8_strict r rfl)
                        ((ihm (skipFrom bs (skipFrom bs v.next + 1)) d hskip3
                          (.bad r) hr).bad_trail r rfl)
                    · rename_i _st o ho
                      rw [← h]
                      have hsite := ihm (skipFrom bs (skipFrom bs v.next + 1)) d hskip3
                        (.depth o) ho
                      exact stepSite_depth (hsite.depth_site o rfl).1 (hsite.depth_site o rfl).2
                    · rw [← h]
                      exact stepSite_exhausted
                  · rename_i _o _n1 _n2
                    rw [← h]
                    refine stepSite_bad (site_skip_le hvnext) (fun he => by cases he)
                      (fun he => by cases he)
                      (fun _ he => by cases he) (fun he => by cases he)
                · rename_i _st r hr
                  rw [← h]
                  rcases (ihv (skipFrom bs (skipFrom bs kp.next + 1)) d hskip2
                    (.bad r) hr).bad_pack rfl with ⟨h1, h2, h3⟩
                  exact stepSite_bad h1 h2 h3
                    ((ihv (skipFrom bs (skipFrom bs kp.next + 1)) d hskip2
                      (.bad r) hr).bad_utf8_strict r rfl)
                    ((ihv (skipFrom bs (skipFrom bs kp.next + 1)) d hskip2
                      (.bad r) hr).bad_trail r rfl)
                · rename_i _st o ho
                  rw [← h]
                  have hsite := ihv (skipFrom bs (skipFrom bs kp.next + 1)) d hskip2
                    (.depth o) ho
                  exact stepSite_depth (hsite.depth_site o rfl).1 (hsite.depth_site o rfl).2
                · rw [← h]
                  exact stepSite_exhausted
              · rename_i _o _n1
                rw [← h]
                refine stepSite_bad hskip (fun he => by cases he) (fun he => by cases he)
                  (fun _ he => by cases he) (fun he => by cases he)
            · rename_i _v _hne
              rw [← h]
              refine stepSite_bad (site_get_le hq) (fun he => by cases he) (fun he => by cases he)
                (fun _ he => by cases he) (fun he => by cases he)
          · rename_i _st r hr
            rw [← h]
            rcases (stringAt_site bs i hq (.bad r) hr).bad_pack rfl with ⟨h1, h2, h3⟩
            exact stepSite_bad h1 h2 h3
              ((stringAt_site bs i hq (.bad r) hr).bad_utf8_strict r rfl)
              ((stringAt_site bs i hq (.bad r) hr).bad_trail r rfl)
          · rename_i _st o ho
            rw [← h]
            have hsite := stringAt_site bs i hq (.depth o) ho
            exact stepSite_depth (hsite.depth_site o rfl).1 (hsite.depth_site o rfl).2
          · rw [← h]
            exact stepSite_exhausted
        · rename_i _o _hne
          rw [← h]
          refine stepSite_bad hi (fun he => by cases he) (fun he => by cases he)
            (fun _ he => by cases he) (fun he => by cases he)

/-! ## The four laws -/

theorem parse_refusal_offset_bound_holds : parse_refusal_offset_bound := by
  intro bs r h
  have hlen : skipFrom bs 0 ≤ bs.length := site_skip_le (Nat.zero_le _)
  have hv := (siteAt_all bs (docFuel bs)).1 (skipFrom bs 0) 0 hlen
  unfold fusedParse at h
  unfold fusedParseWith at h
  dsimp only at h
  split at h
  · rename_i p hp
    split at h
    · rename_i htrail
      unfold resolveRefusal at h
      split at h
      · injection h with hr
        rw [← hr]
        show skipFrom bs p.next ≤ bs.length
        omega
      · injection h with hr
        rw [← hr]
        exact Nat.le_refl _
    · cases h
  · rename_i r' hp
    unfold resolveRefusal at h
    split at h
    · injection h with hr
      rw [← hr]
      exact (hv (.bad r') hp).bad_le r' rfl
    · injection h with hr
      rw [← hr]
      exact Nat.le_refl _
  · rename_i o ho
    unfold resolveDepth at h
    split at h
    · cases h
    · injection h with hr
      rw [← hr]
      exact Nat.le_refl _
  · cases h

theorem parse_depth_offset_site_holds : parse_depth_offset_site := by
  intro bs o h
  have hlen : skipFrom bs 0 ≤ bs.length := site_skip_le (Nat.zero_le _)
  have hv := (siteAt_all bs (docFuel bs)).1 (skipFrom bs 0) 0 hlen
  unfold fusedParse at h
  unfold fusedParseWith at h
  dsimp only at h
  split at h
  · rename_i p hp
    split at h
    · rename_i htrail
      unfold resolveRefusal at h
      split at h <;> cases h
    · cases h
  · rename_i r' hp
    unfold resolveRefusal at h
    split at h <;> cases h
  · rename_i o' ho
    unfold resolveDepth at h
    split at h
    · rename_i hstrict
      injection h with ho'
      rw [← ho']
      exact (hv (.depth o') ho).depth_site o' rfl
    · cases h
  · cases h

theorem parse_unexpected_end_site_holds : parse_unexpected_end_site := by
  intro bs r h hreason
  have hlen : skipFrom bs 0 ≤ bs.length := site_skip_le (Nat.zero_le _)
  have hv := (siteAt_all bs (docFuel bs)).1 (skipFrom bs 0) 0 hlen
  unfold fusedParse at h
  unfold fusedParseWith at h
  dsimp only at h
  split at h
  · rename_i p hp
    split at h
    · rename_i htrail
      unfold resolveRefusal at h
      split at h
      · injection h with hr
        rw [← hr] at hreason
        cases hreason
      · injection h with hr
        rw [← hr] at hreason
        cases hreason
    · cases h
  · rename_i r' hp
    unfold resolveRefusal at h
    split at h
    · rename_i hstrict
      injection h with hr
      rw [← hr] at hreason ⊢
      exact (hv (.bad r') hp).bad_end r' rfl hreason
    · injection h with hr
      rw [← hr] at hreason
      cases hreason
  · rename_i o ho
    unfold resolveDepth at h
    split at h
    · cases h
    · rename_i hstrict
      injection h with hr
      rw [← hr] at hreason
      cases hreason
  · cases h

/-- The UTF-8 precedence law, conditional on the whole-document recheck being
the `Utf8Chars` relation.  The assembly instantiates it with the proved
`strictUtf8_iff` slice. -/
theorem parse_utf8_precedence_of (hUtf8 : StrictUtf8Iff) : parse_utf8_precedence := by
  refine ⟨?_, ?_, ?_⟩
  · intro bs r h hne
    unfold fusedParse at h
    unfold fusedParseWith at h
    dsimp only at h
    split at h
    · rename_i p hp
      split at h
      · rename_i htrail
        unfold resolveRefusal at h
        split at h
        · rename_i hstrict
          exact (hUtf8 bs).mp hstrict
        · rename_i hstrict
          injection h with hr
          rw [← hr] at hne
          exact absurd rfl hne
      · cases h
    · rename_i r' hp
      unfold resolveRefusal at h
      split at h
      · rename_i hstrict
        exact (hUtf8 bs).mp hstrict
      · rename_i hstrict
        injection h with hr
        rw [← hr] at hne
        exact absurd rfl hne
    · rename_i o ho
      unfold resolveDepth at h
      split at h
      · cases h
      · injection h with hr
        rw [← hr] at hne
        exact absurd rfl hne
    · cases h
  · intro bs r h hbad
    have hlen : skipFrom bs 0 ≤ bs.length := site_skip_le (Nat.zero_le _)
    have hv := (siteAt_all bs (docFuel bs)).1 (skipFrom bs 0) 0 hlen
    unfold fusedParse at h
    unfold fusedParseWith at h
    dsimp only at h
    split at h
    · rename_i p hp
      split at h
      · rename_i htrail
        unfold resolveRefusal at h
        split at h
        · injection h with hr
          rw [← hr] at hbad
          cases hbad
        · injection h with hr
          rw [← hr]
      · cases h
    · rename_i r' hp
      unfold resolveRefusal at h
      split at h
      · injection h with hr
        rw [← hr] at hbad ⊢
        exact (hv (.bad r') hp).bad_utf8 r' rfl hbad
      · injection h with hr
        rw [← hr]
    · rename_i o ho
      unfold resolveDepth at h
      split at h
      · cases h
      · injection h with hr
        rw [← hr]
    · cases h
  · intro bs o h
    unfold fusedParse at h
    unfold fusedParseWith at h
    dsimp only at h
    split at h
    · rename_i p hp
      split at h
      · rename_i htrail
        unfold resolveRefusal at h
        split at h <;> cases h
      · cases h
    · rename_i r' hp
      unfold resolveRefusal at h
      split at h <;> cases h
    · rename_i o' ho
      unfold resolveDepth at h
      split at h
      · rename_i hstrict
        injection h with ho'
        exact (hUtf8 bs).mp hstrict
      · cases h
    · cases h

/-- The observable-pair refusal classification, conditional on the
whole-document recheck being the `Utf8Chars` relation.  `badUtf8` is the
whole-document verdict and nothing else; an `unexpectedEnd` is reported at a
quote and trailing data before the document's end, while every other reason
carries an in-document offset; a depth verdict needs a document that is UTF-8.
The relational per-reason sites are not functions of `(bs, r)` and are not
claimed here. -/
theorem refusal_classification_of (hUtf8 : StrictUtf8Iff) : refusal_classification := by
  refine ⟨?_, parse_depth_offset_site_holds, ?_⟩
  · intro bs r h
    have hlen : skipFrom bs 0 ≤ bs.length := site_skip_le (Nat.zero_le _)
    have hv := (siteAt_all bs (docFuel bs)).1 (skipFrom bs 0) 0 hlen
    unfold fusedParse at h
    unfold fusedParseWith at h
    dsimp only at h
    split at h
    · rename_i p hp
      split at h
      · rename_i htrail
        unfold resolveRefusal at h
        split at h
        · rename_i hstrict
          injection h with hr
          rw [← hr]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · constructor
            · intro hbad; cases hbad
            · intro hnc; exact absurd ((hUtf8 bs).mp hstrict) hnc
          · intro hbad; cases hbad
          · intro hend; cases hend
          · intro _; exact htrail
          · intro _; exact ⟨hstrict, Nat.le_of_lt htrail⟩
        · rename_i hstrict
          injection h with hr
          rw [← hr]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · constructor
            · intro _ hnc; exact hstrict ((hUtf8 bs).mpr hnc)
            · intro _; rfl
          · intro _; rfl
          · intro hend; cases hend
          · intro htr; cases htr
          · intro hne; exact absurd rfl hne
      · cases h
    · rename_i r' hp
      unfold resolveRefusal at h
      split at h
      · rename_i hstrict
        injection h with hr
        rw [← hr]
        have hsite := hv (.bad r') hp
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · constructor
          · intro hbad; exact absurd hbad (hsite.bad_utf8_strict r' rfl hstrict)
          · intro hnc; exact absurd ((hUtf8 bs).mp hstrict) hnc
        · intro hbad; exact hsite.bad_utf8 r' rfl hbad
        · intro hend; exact hsite.bad_end r' rfl hend
        · intro htr; exact absurd htr (hsite.bad_trail r' rfl)
        · intro _; exact ⟨hstrict, hsite.bad_le r' rfl⟩
      · rename_i hstrict
        injection h with hr
        rw [← hr]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · constructor
          · intro _ hnc; exact hstrict ((hUtf8 bs).mpr hnc)
          · intro _; rfl
        · intro _; rfl
        · intro hend; cases hend
        · intro htr; cases htr
        · intro hne; exact absurd rfl hne
    · rename_i o ho
      unfold resolveDepth at h
      split at h
      · cases h
      · rename_i hstrict
        injection h with hr
        rw [← hr]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · constructor
          · intro _ hnc; exact hstrict ((hUtf8 bs).mpr hnc)
          · intro _; rfl
        · intro _; rfl
        · intro hend; cases hend
        · intro htr; cases htr
        · intro hne; exact absurd rfl hne
    · cases h
  · intro bs o hnc h
    unfold fusedParse at h
    unfold fusedParseWith at h
    dsimp only at h
    split at h
    · rename_i p hp
      split at h
      · rename_i htrail
        unfold resolveRefusal at h
        split at h <;> cases h
      · cases h
    · rename_i r' hp
      unfold resolveRefusal at h
      split at h <;> cases h
    · rename_i o' ho
      unfold resolveDepth at h
      split at h
      · rename_i hstrict
        injection h with ho'
        exact hnc ((hUtf8 bs).mp hstrict)
      · cases h
    · cases h

/-! ## Concrete witnesses -/

/-- The leading-zero document `01` is refused at the byte after the zero. -/
theorem siteWitnessLeadingZero :
    (1 : Nat) ≤ (ByteString.literal [0x30, 0x31]).length :=
  parse_refusal_offset_bound_holds (ByteString.literal [0x30, 0x31]) ⟨.badNumber, 1⟩
    (by decide +kernel)

/-- The unterminated string `"a` is reported at its opening quote. -/
theorem siteWitnessUnterminated :
    (ByteString.literal [0x22, 0x61])[0]? = some 0x22 :=
  parse_unexpected_end_site_holds (ByteString.literal [0x22, 0x61]) ⟨.unexpectedEnd, 0⟩
    (by decide +kernel) rfl

/-- 1025 opening brackets hit the depth limit at the 1025th bracket.  The
fused verdict on the tower is a separate computation; this states the site
the law delivers for it. -/
theorem siteWitnessDepth_of
    (h : fusedParse (ByteString.literal (List.replicate 1025 (0x5B : UInt8))) =
      .depthExceeded 1024) :
    (1024 : Nat) < (ByteString.literal (List.replicate 1025 (0x5B : UInt8))).length ∧
      ((ByteString.literal (List.replicate 1025 (0x5B : UInt8)))[1024]? = some 0x5B ∨
       (ByteString.literal (List.replicate 1025 (0x5B : UInt8)))[1024]? = some 0x7B) :=
  parse_depth_offset_site_holds (ByteString.literal (List.replicate 1025 (0x5B : UInt8))) 1024 h

/-- A lone `0xFF` is refused as bad UTF-8 at the document's end. -/
theorem siteWitnessBadUtf8 :
    (fusedParse (ByteString.literal [0xFF])).offsetCode = 1 := by
  have h : fusedParse (ByteString.literal [0xFF]) = .invalid ⟨.badUtf8, 1⟩ := by
    decide +kernel
  rw [h]
  rfl

/-- The trailing-junk document `[]x` is refused at offset 2, the byte after the
value. -/
theorem siteWitnessTrailingData :
    fusedParse (ByteString.literal [0x5B, 0x5D, 0x78]) =
      .invalid ⟨.trailingData, 2⟩ := by
  decide +kernel

end Zigolean.ParserProof.ModelFused

#print axioms Zigolean.ParserProof.ModelFused.parse_refusal_offset_bound_holds
#print axioms Zigolean.ParserProof.ModelFused.parse_depth_offset_site_holds
#print axioms Zigolean.ParserProof.ModelFused.parse_unexpected_end_site_holds
#print axioms Zigolean.ParserProof.ModelFused.parse_utf8_precedence_of
#print axioms Zigolean.ParserProof.ModelFused.refusal_classification_of
#print axioms Zigolean.ParserProof.ModelFused.siteWitnessLeadingZero
#print axioms Zigolean.ParserProof.ModelFused.siteWitnessUnterminated
#print axioms Zigolean.ParserProof.ModelFused.siteWitnessDepth_of
#print axioms Zigolean.ParserProof.ModelFused.siteWitnessBadUtf8
#print axioms Zigolean.ParserProof.ModelFused.siteWitnessTrailingData
