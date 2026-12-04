/-
# Semantic verdict ↔ reference scanner bridge

`stepVerdict` is one step of the pinned `scanCharsL`, returning an explicit
`Step` (`cont off rest`, `reject reason off`, `ended`, `ok rest`). The escape,
`\u` and joined-pair tails are `escapeStep`, `uStep` and `pairStep`; they are
non-recursive, so their per-shape equations are ordinary. `scanVerdictFromFuel`
is structurally recursive on the fuel and matches on the step result;
`scanVerdictFrom off l` starts it at `l.length + 1`. `verdictOf` maps the
position scan's `Except` to the same result.
-/
import Zigolean.ParserProof.StringBody.Verdict
import LeanLLVM.JSON.Scan

namespace Zigolean.ParserProof.StringBody

open LeanLLVM.JSON
open Zigolean.ParserProof.Agreement
open Zigolean.ParserProof.Reference

/-! ## The verdict scanner -/

/-- The verdict scanner's result. -/
inductive ScanVerdict where
  | ok (rest : List Nat)
  | reject (reason : BodyReject) (off : Nat)
  | ended
deriving Repr, DecidableEq

/-- One scan step: continue at an offset, refuse, finish, or accept a quote. -/
inductive Step where
  | cont (off : Nat) (rest : List Nat)
  | reject (reason : BodyReject) (off : Nat)
  | ended
  | ok (rest : List Nat)
deriving Repr, DecidableEq

/-- The joined pair of a `\u` escape: the reader after the first four hex digits. -/
def pairStep (off c : Nat) (l : List Nat) : Step :=
  if l.length < 6 then .reject .unpairedSurrogate off
  else
    match l with
    | 0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3 =>
        match hex4Nat l0 l1 l2 l3 with
        | none => .reject .badEscape (off + 8)
        | some lo =>
            if 0xDC00 ≤ lo ∧ lo ≤ 0xDFFF then
              let cp := 0x10000 + (c - 0xD800) * 0x400 + (lo - 0xDC00)
              if IsNoncharacter cp then .reject .noncharacter off
              else .cont (off + 12) rest3
            else .reject .unpairedSurrogate off
    | _ => .reject .unpairedSurrogate off

/-- The `\u` escape's tail: the four hex digits and the possible joined pair. -/
def uStep : Nat → List Nat → Step
  | off, h0 :: h1 :: h2 :: h3 :: rest2 =>
      match hex4Nat h0 h1 h2 h3 with
      | none => .reject .badEscape (off + 2)
      | some c =>
          if 0xD800 ≤ c ∧ c ≤ 0xDBFF then pairStep off c rest2
          else if 0xDC00 ≤ c ∧ c ≤ 0xDFFF then .reject .unpairedSurrogate off
          else if IsNoncharacter c then .reject .noncharacter off
          else .cont (off + 6) rest2
  | off, _ => .ended

/-- The tail after a backslash: a simple escape, a `\u` escape, or a bad escape. -/
def escapeStep : Nat → List Nat → Step
  | _, [] => .ended
  | off, e :: rest1 =>
      if isEscByte e then
        match EscVal (UInt8.ofNat e) with
        | some c =>
            if IsNoncharacter c then .reject .noncharacter off
            else .cont (off + 2) rest1
        | none => .reject .badEscape off
      else if e = 0x75 then uStep off rest1
      else .reject .badEscape off

/-- One step of the pinned string-body scan. -/
def stepVerdict (off : Nat) : List Nat → Step
  | [] => .ended
  | b :: rest =>
      if b = 0x22 then .ok rest
      else if b = 0x5C then escapeStep off rest
      else if b < 0x20 then .reject .controlCharacter off
      else if b < 0x80 then .cont (off + 1) rest
      else .reject .badEscape off

/-- The fuel-driven verdict scan; the step decides what happens next. -/
def scanVerdictFromFuel : Nat → Nat → List Nat → ScanVerdict
  | 0, _, _ => .ended
  | fuel + 1, off, l =>
      match stepVerdict off l with
      | .cont off' rest' => scanVerdictFromFuel fuel off' rest'
      | .reject r o => .reject r o
      | .ended => .ended
      | .ok rest => .ok rest

/-- Run one step's continuation with the given fuel. -/
def Step.run : Nat → Step → ScanVerdict
  | fuel, .cont off rest => scanVerdictFromFuel fuel off rest
  | _, .reject r o => .reject r o
  | _, .ended => .ended
  | _, .ok rest => .ok rest

/-- The pinned string-body scan, mirrored over the logical byte list. -/
def scanVerdictFrom (off : Nat) (l : List Nat) : ScanVerdict :=
  scanVerdictFromFuel (l.length + 1) off l

/-- The position scan's `Except` mapped to the verdict scanner's result. -/
def verdictOf : Except ScanError (List Nat × Bytes) → ScanVerdict
  | .error .ended => .ended
  | .error (.badEscape k) => .reject .badEscape k
  | .error (.badUTF8 k) => .reject .badEscape k
  | .error (.controlCharacter k) => .reject .controlCharacter k
  | .error (.unpairedSurrogate k) => .reject .unpairedSurrogate k
  | .error (.noncharacter k) => .reject .noncharacter k
  | .ok (_, rest) => .ok (rest.data.toList.map UInt8.toNat)

/-! ## Byte conversions -/

/-- `UInt8.ofNat` is injective on the covered bytes. -/
theorem ofNat_ne {b x : Nat} (hb : b < 256) (hx : x < 256) (h : b ≠ x) :
    UInt8.ofNat b ≠ UInt8.ofNat x :=
  fun he => h ((ofNat_eq_iff hb hx).mp he)

/-- A covered natural's `UInt8.ofNat` has that natural as its value. -/
theorem ofNat_toNat {b : Nat} (hb : b < 256) : (UInt8.ofNat b).toNat = b := by
  show (OfNat.ofNat b : UInt8).toNat = b
  rw [UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by simpa [UInt8.size] using hb)]

/-- A below-`0x80` natural maps to a below-`0x80` byte. -/
theorem ofNat_lt_80 {b : Nat} (hb : b < 0x80) : UInt8.ofNat b < 0x80 := by
  rw [UInt8.lt_iff_toNat_lt]
  rw [ofNat_toNat (by omega)]
  have h80 : (0x80 : UInt8).toNat = 0x80 := by decide
  rw [h80]
  exact hb

/-- The natural value of a byte whose image is a covered numeral. -/
theorem ofNat_eq_toNat {b : Nat} {x : UInt8} (hb : b < 256) :
    UInt8.ofNat b = x ↔ b = x.toNat := by
  rw [← UInt8.toNat_inj, ofNat_toNat hb]

/-- A byte below `0x80` is not a noncharacter. -/
theorem noncharacter_of_lt {b : Nat} (hb : b < 0x80) : IsNoncharacter b = false := by
  have h := (charAllowed_of_ascii (b := UInt8.ofNat b) (ofNat_lt_80 hb)).2
  rwa [ofNat_toNat (by omega)] at h

/-- A hex digit is neither the delimiter nor the backslash. -/
theorem hexVal_ne {b x : Nat} (h : hexVal b = some x) : b ≠ 0x22 ∧ b ≠ 0x5C := by
  unfold hexVal at h
  split at h
  · omega
  · split at h
    · omega
    · split at h
      · omega
      · simp at h

/-- On the ASCII domain a non-hex four-digit word has no reference `Hex4`. -/
theorem hex4Nat_none {a b c d : Nat}
    (ha : a < 0x80) (hb : b < 0x80) (hc : c < 0x80) (hd : d < 0x80)
    (hx : hex4Nat a b c d = none) :
    Hex4 (UInt8.ofNat a) (UInt8.ofNat b) (UInt8.ofNat c) (UInt8.ofNat d) = none := by
  cases hy : Hex4 (UInt8.ofNat a) (UInt8.ofNat b) (UInt8.ofNat c) (UInt8.ofNat d) with
  | none => rfl
  | some n =>
      have hdig : ∀ x, x ∈ [a, b, c, d] → x < 0x80 := by
        intro x hx'
        simp at hx'
        rcases hx' with rfl | rfl | rfl | rfl <;> assumption
      exact absurd ((hex4Nat_iff hdig).mpr hy) (by rw [hx]; simp)

/-- On the ASCII domain a non-simple escape byte has no reference `EscVal`. -/
theorem escVal_none {b : Nat} (hb : b < 0x80) (h : isEscByte b = false) :
    EscVal (UInt8.ofNat b) = none := by
  cases hv : EscVal (UInt8.ofNat b) with
  | none => rfl
  | some v => exact absurd ((escVal_iff hb).mpr ⟨v, hv⟩) (by rw [h]; simp)

/-- The byte view of a prefix, dropped at `j`, is the byte view of the suffix. -/
theorem docView_drop (doc : List Nat) (n j : Nat) :
    (docView doc n).drop j = bytesOf ((doc.drop j).take (n - j)) := by
  unfold docView
  rw [bytesOf_drop, List.drop_take]

/-- Two equal drops of a byte string at indices inside it have equal indices. -/
theorem drop_index_eq {bs : Bytes} {i j : Nat}
    (hi : i ≤ bs.size) (hj : j ≤ bs.size) (h : bs.drop i = bs.drop j) : i = j := by
  have hl := congrArg ByteString.length h
  rw [ByteString.length_drop, ByteString.length_drop, ByteString.length_eq_size] at hl
  omega

/-! ## Step reductions -/

theorem stepVerdict_nil (off : Nat) : stepVerdict off [] = .ended := rfl

theorem stepVerdict_quote (off : Nat) (rest : List Nat) :
    stepVerdict off (0x22 :: rest) = .ok rest := by
  unfold stepVerdict; simp

theorem stepVerdict_backslash (off : Nat) (rest : List Nat) :
    stepVerdict off (0x5C :: rest) = escapeStep off rest := by
  unfold stepVerdict; simp

theorem stepVerdict_control (off b : Nat) (rest : List Nat) (hb : b < 0x20) :
    stepVerdict off (b :: rest) = .reject .controlCharacter off := by
  have hq : b ≠ 0x22 := by intro h; subst h; simp at hb
  have hs : b ≠ 0x5C := by intro h; subst h; simp at hb
  unfold stepVerdict; simp [hq, hs, hb]

theorem stepVerdict_ascii (off b : Nat) (rest : List Nat)
    (hge : ¬ b < 0x20) (hlt : b < 0x80) (hq : b ≠ 0x22) (hs : b ≠ 0x5C) :
    stepVerdict off (b :: rest) = .cont (off + 1) rest := by
  unfold stepVerdict; simp [hq, hs, hge, hlt]

theorem stepVerdict_nonascii (off b : Nat) (rest : List Nat)
    (hge : ¬ b < 0x20) (hge80 : ¬ b < 0x80) (hq : b ≠ 0x22) (hs : b ≠ 0x5C) :
    stepVerdict off (b :: rest) = .reject .badEscape off := by
  unfold stepVerdict; simp [hq, hs, hge, hge80]

theorem escapeStep_nil (off : Nat) : escapeStep off [] = .ended := rfl

theorem escapeStep_simple (off e : Nat) (rest1 : List Nat) (c : Nat)
    (hsimple : isEscByte e = true) (hv : EscVal (UInt8.ofNat e) = some c)
    (hnc : IsNoncharacter c = false) :
    escapeStep off (e :: rest1) = .cont (off + 2) rest1 := by
  unfold escapeStep; simp [hsimple, hv, hnc]

theorem escapeStep_simple_nc (off e : Nat) (rest1 : List Nat) (c : Nat)
    (hsimple : isEscByte e = true) (hv : EscVal (UInt8.ofNat e) = some c)
    (hnc : IsNoncharacter c = true) :
    escapeStep off (e :: rest1) = .reject .noncharacter off := by
  unfold escapeStep; simp [hsimple, hv, hnc]

theorem escapeStep_bad (off e : Nat) (rest1 : List Nat)
    (hsimple : isEscByte e = false) (hu : e ≠ 0x75) :
    escapeStep off (e :: rest1) = .reject .badEscape off := by
  unfold escapeStep; simp [hsimple, hu]

theorem escapeStep_uchar (off e : Nat) (rest1 : List Nat) (hu : e = 0x75) :
    escapeStep off (e :: rest1) = uStep off rest1 := by
  subst hu
  unfold escapeStep
  have hs : isEscByte 0x75 = false := by decide
  simp [hs]

theorem uStep_uchar (off h0 h1 h2 h3 : Nat) (rest2 : List Nat) (c : Nat)
    (hx : hex4Nat h0 h1 h2 h3 = some c)
    (hhi : ¬ (0xD800 ≤ c ∧ c ≤ 0xDBFF))
    (hlo : ¬ (0xDC00 ≤ c ∧ c ≤ 0xDFFF))
    (hnc : IsNoncharacter c = false) :
    uStep off (h0 :: h1 :: h2 :: h3 :: rest2) = .cont (off + 6) rest2 := by
  unfold uStep; simp [hx, hhi, hlo, hnc]

theorem uStep_uchar_nc (off h0 h1 h2 h3 : Nat) (rest2 : List Nat) (c : Nat)
    (hx : hex4Nat h0 h1 h2 h3 = some c)
    (hhi : ¬ (0xD800 ≤ c ∧ c ≤ 0xDBFF))
    (hlo : ¬ (0xDC00 ≤ c ∧ c ≤ 0xDFFF))
    (hnc : IsNoncharacter c = true) :
    uStep off (h0 :: h1 :: h2 :: h3 :: rest2) = .reject .noncharacter off := by
  unfold uStep; simp [hx, hhi, hlo, hnc]

theorem uStep_uchar_badHex (off h0 h1 h2 h3 : Nat) (rest2 : List Nat)
    (hx : hex4Nat h0 h1 h2 h3 = none) :
    uStep off (h0 :: h1 :: h2 :: h3 :: rest2) = .reject .badEscape (off + 2) := by
  unfold uStep; simp [hx]

theorem uStep_uchar_low (off h0 h1 h2 h3 : Nat) (rest2 : List Nat) (c : Nat)
    (hx : hex4Nat h0 h1 h2 h3 = some c) (hlo : 0xDC00 ≤ c ∧ c ≤ 0xDFFF) :
    uStep off (h0 :: h1 :: h2 :: h3 :: rest2) = .reject .unpairedSurrogate off := by
  obtain ⟨hlo1, hlo2⟩ := hlo
  unfold uStep; simp [hx, hlo1, hlo2]
  omega

theorem uStep_pair (off h0 h1 h2 h3 : Nat) (rest2 : List Nat) (c : Nat)
    (hx : hex4Nat h0 h1 h2 h3 = some c) (hhi : 0xD800 ≤ c ∧ c ≤ 0xDBFF) :
    uStep off (h0 :: h1 :: h2 :: h3 :: rest2) = pairStep off c rest2 := by
  obtain ⟨hhi1, hhi2⟩ := hhi
  unfold uStep; simp [hx, hhi1, hhi2]

theorem uStep_short (off : Nat) (l : List Nat) (hl : l.length < 4) :
    uStep off l = .ended := by
  cases l with
  | nil => rfl
  | cons a l1 =>
      cases l1 with
      | nil => rfl
      | cons b l2 =>
          cases l2 with
          | nil => rfl
          | cons c l3 =>
              cases l3 with
              | nil => rfl
              | cons d l4 => exact absurd hl (by simp only [List.length_cons]; omega)

theorem pairStep_ok (off c : Nat) (l0 l1 l2 l3 : Nat) (rest3 : List Nat) (lo : Nat)
    (hy : hex4Nat l0 l1 l2 l3 = some lo) (hlo : 0xDC00 ≤ lo ∧ lo ≤ 0xDFFF)
    (hnc : IsNoncharacter (0x10000 + (c - 0xD800) * 0x400 + (lo - 0xDC00)) = false) :
    pairStep off c (0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3) =
      .cont (off + 12) rest3 := by
  obtain ⟨hlo1, hlo2⟩ := hlo
  unfold pairStep
  rw [if_neg (by simp only [List.length_cons]; omega)]
  simp [hy, hlo1, hlo2, hnc]

theorem pairStep_nc (off c : Nat) (l0 l1 l2 l3 : Nat) (rest3 : List Nat) (lo : Nat)
    (hy : hex4Nat l0 l1 l2 l3 = some lo) (hlo : 0xDC00 ≤ lo ∧ lo ≤ 0xDFFF)
    (hnc : IsNoncharacter (0x10000 + (c - 0xD800) * 0x400 + (lo - 0xDC00)) = true) :
    pairStep off c (0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3) =
      .reject .noncharacter off := by
  obtain ⟨hlo1, hlo2⟩ := hlo
  unfold pairStep; simp [hy, hlo1, hlo2, hnc]

theorem pairStep_badHex (off c : Nat) (l0 l1 l2 l3 : Nat) (rest3 : List Nat)
    (hy : hex4Nat l0 l1 l2 l3 = none) :
    pairStep off c (0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3) =
      .reject .badEscape (off + 8) := by
  unfold pairStep
  rw [if_neg (by simp only [List.length_cons]; omega)]
  simp [hy]

theorem pairStep_badLow (off c : Nat) (l0 l1 l2 l3 : Nat) (rest3 : List Nat) (lo : Nat)
    (hy : hex4Nat l0 l1 l2 l3 = some lo) (hlo : ¬ (0xDC00 ≤ lo ∧ lo ≤ 0xDFFF)) :
    pairStep off c (0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3) =
      .reject .unpairedSurrogate off := by
  unfold pairStep
  rw [if_neg (by simp only [List.length_cons]; omega)]
  simp [hy, hlo]

theorem pairStep_short (off c : Nat) (l : List Nat) (hl : l.length < 6) :
    pairStep off c l = .reject .unpairedSurrogate off := by
  unfold pairStep
  rw [if_pos hl]

theorem pairStep_noEscape (off c z0 z1 z2 z3 z4 z5 : Nat) (rest : List Nat)
    (hz : z0 ≠ 0x5C) :
    pairStep off c (z0 :: z1 :: z2 :: z3 :: z4 :: z5 :: rest) =
      .reject .unpairedSurrogate off := by
  unfold pairStep
  rw [if_neg (by simp only [List.length_cons]; omega)]
  simp [hz]

theorem pairStep_noU (off c z1 z2 z3 z4 z5 : Nat) (rest : List Nat) (hz : z1 ≠ 0x75) :
    pairStep off c (0x5C :: z1 :: z2 :: z3 :: z4 :: z5 :: rest) =
      .reject .unpairedSurrogate off := by
  unfold pairStep
  rw [if_neg (by simp only [List.length_cons]; omega)]
  simp [hz]

/-! ## Fuel reductions -/

theorem scanVerdictFromFuel_succ (fuel off : Nat) (l : List Nat) :
    scanVerdictFromFuel (fuel + 1) off l = Step.run fuel (stepVerdict off l) := by
  rw [scanVerdictFromFuel]
  unfold Step.run
  cases stepVerdict off l <;> rfl

theorem scanVerdictFrom_cons (off b : Nat) (rest : List Nat) :
    scanVerdictFrom off (b :: rest) = Step.run (rest.length + 1) (stepVerdict off (b :: rest)) := by
  unfold scanVerdictFrom
  rw [scanVerdictFromFuel]
  unfold Step.run
  cases stepVerdict off (b :: rest) <;> rfl

theorem scanVerdictFrom_nil (off : Nat) : scanVerdictFrom off [] = .ended := rfl

theorem scanVerdictFrom_quote (off : Nat) (rest : List Nat) :
    scanVerdictFrom off (0x22 :: rest) = .ok rest := by
  rw [scanVerdictFrom_cons, stepVerdict_quote]; rfl

theorem scanVerdictFrom_control (off b : Nat) (rest : List Nat) (hb : b < 0x20) :
    scanVerdictFrom off (b :: rest) = .reject .controlCharacter off := by
  rw [scanVerdictFrom_cons, stepVerdict_control off b rest hb]; rfl

theorem scanVerdictFrom_nonascii (off b : Nat) (rest : List Nat)
    (hge : ¬ b < 0x20) (hge80 : ¬ b < 0x80) (hq : b ≠ 0x22) (hs : b ≠ 0x5C) :
    scanVerdictFrom off (b :: rest) = .reject .badEscape off := by
  rw [scanVerdictFrom_cons, stepVerdict_nonascii off b rest hge hge80 hq hs]; rfl

theorem scanVerdictFrom_ascii (off b : Nat) (rest : List Nat)
    (hge : ¬ b < 0x20) (hlt : b < 0x80) (hq : b ≠ 0x22) (hs : b ≠ 0x5C) :
    scanVerdictFrom off (b :: rest) = scanVerdictFrom (off + 1) rest := by
  rw [scanVerdictFrom_cons, stepVerdict_ascii off b rest hge hlt hq hs]
  rfl

theorem scanVerdictFrom_backslash (off : Nat) (rest : List Nat) :
    scanVerdictFrom off (0x5C :: rest) = (escapeStep off rest).run (rest.length + 1) := by
  rw [scanVerdictFrom_cons, stepVerdict_backslash]

/-! ## Continuation length

Each step's continuing branch leaves a strict suffix, so the continuation is
strictly shorter than the input. The fuel stability below needs exactly this
strict decrease: the recursive call's fuel is one less, and its input's length
plus one must still fit.
-/

/-- A joined-pair step's continuation is a strict suffix. -/
theorem pairStep_cont_lt (off c : Nat) (l : List Nat) (off' : Nat) (rest' : List Nat)
    (h : pairStep off c l = .cont off' rest') : rest'.length < l.length := by
  by_cases hl : l.length < 6
  · rw [pairStep_short off c l hl] at h; cases h
  · cases l with
    | nil => exact absurd (by simp) hl
    | cons z0 l1 => cases l1 with
      | nil => exact absurd (by simp) hl
      | cons z1 l2 => cases l2 with
        | nil => exact absurd (by simp) hl
        | cons z2 l3 => cases l3 with
          | nil => exact absurd (by simp) hl
          | cons z3 l4 => cases l4 with
            | nil => exact absurd (by simp) hl
            | cons z4 l5 => cases l5 with
              | nil => exact absurd (by simp) hl
              | cons z5 rest3 =>
                  by_cases hz0 : z0 = 0x5C
                  · subst hz0
                    by_cases hz1 : z1 = 0x75
                    · subst hz1
                      cases hy : hex4Nat z2 z3 z4 z5 with
                      | none =>
                          rw [pairStep_badHex off c z2 z3 z4 z5 rest3 hy] at h; cases h
                      | some lo =>
                          by_cases hlo : 0xDC00 ≤ lo ∧ lo ≤ 0xDFFF
                          · cases hnc : IsNoncharacter
                                (0x10000 + (c - 0xD800) * 0x400 + (lo - 0xDC00)) with
                            | true =>
                                rw [pairStep_nc off c z2 z3 z4 z5 rest3 lo hy hlo hnc] at h; cases h
                            | false =>
                                rw [pairStep_ok off c z2 z3 z4 z5 rest3 lo hy hlo hnc] at h
                                cases h
                                simp only [List.length_cons]; omega
                          · rw [pairStep_badLow off c z2 z3 z4 z5 rest3 lo hy hlo] at h; cases h
                    · rw [pairStep_noU off c z1 z2 z3 z4 z5 rest3 hz1] at h; cases h
                  · rw [pairStep_noEscape off c z0 z1 z2 z3 z4 z5 rest3 hz0] at h; cases h

/-- A `\u` step's continuation is a strict suffix. -/
theorem uStep_cont_lt (off : Nat) (l : List Nat) (off' : Nat) (rest' : List Nat)
    (h : uStep off l = .cont off' rest') : rest'.length < l.length := by
  cases l with
  | nil => rw [uStep_short off [] (by simp)] at h; cases h
  | cons h0 l1 => cases l1 with
    | nil => rw [uStep_short off [h0] (by simp)] at h; cases h
    | cons h1 l2 => cases l2 with
      | nil => rw [uStep_short off [h0, h1] (by simp)] at h; cases h
      | cons h2 l3 => cases l3 with
        | nil => rw [uStep_short off [h0, h1, h2] (by simp)] at h; cases h
        | cons h3 rest2 =>
            cases hx : hex4Nat h0 h1 h2 h3 with
            | none =>
                rw [uStep_uchar_badHex off h0 h1 h2 h3 rest2 hx] at h; cases h
            | some c =>
                by_cases hhi : 0xD800 ≤ c ∧ c ≤ 0xDBFF
                · rw [uStep_pair off h0 h1 h2 h3 rest2 c hx hhi] at h
                  have := pairStep_cont_lt off c rest2 off' rest' h
                  simp only [List.length_cons]; omega
                · by_cases hlo : 0xDC00 ≤ c ∧ c ≤ 0xDFFF
                  · rw [uStep_uchar_low off h0 h1 h2 h3 rest2 c hx hlo] at h; cases h
                  · cases hnc : IsNoncharacter c with
                    | true => rw [uStep_uchar_nc off h0 h1 h2 h3 rest2 c hx hhi hlo hnc] at h; cases h
                    | false =>
                        rw [uStep_uchar off h0 h1 h2 h3 rest2 c hx hhi hlo hnc] at h
                        cases h
                        simp only [List.length_cons]; omega

/-- An escape step's continuation is a strict suffix. -/
theorem escapeStep_cont_lt (off : Nat) (l : List Nat) (off' : Nat) (rest' : List Nat)
    (h : escapeStep off l = .cont off' rest') : rest'.length < l.length := by
  cases l with
  | nil => rw [escapeStep_nil] at h; cases h
  | cons e rest1 =>
      cases hes : isEscByte e with
      | true =>
          cases hv : EscVal (UInt8.ofNat e) with
          | none =>
              have hbad : escapeStep off (e :: rest1) = .reject .badEscape off := by
                unfold escapeStep; simp [hes, hv]
              rw [hbad] at h; cases h
          | some c =>
              cases hnc : IsNoncharacter c with
              | true => rw [escapeStep_simple_nc off e rest1 c hes hv hnc] at h; cases h
              | false =>
                  rw [escapeStep_simple off e rest1 c hes hv hnc] at h
                  cases h
                  simp only [List.length_cons]; omega
      | false =>
          by_cases hu : e = 0x75
          · subst hu
            rw [escapeStep_uchar off 0x75 rest1 rfl] at h
            have := uStep_cont_lt off rest1 off' rest' h
            simp only [List.length_cons]; omega
          · rw [escapeStep_bad off e rest1 hes hu] at h; cases h

/-- A step's continuation is a strict suffix. -/
theorem stepVerdict_cont_lt (off : Nat) (l : List Nat) (off' : Nat) (rest' : List Nat)
    (h : stepVerdict off l = .cont off' rest') : rest'.length < l.length := by
  cases l with
  | nil => rw [stepVerdict_nil] at h; cases h
  | cons b rest =>
      by_cases hq : b = 0x22
      · subst hq; rw [stepVerdict_quote] at h; cases h
      · by_cases hs : b = 0x5C
        · subst hs
          rw [stepVerdict_backslash] at h
          have := escapeStep_cont_lt off rest off' rest' h
          simp only [List.length_cons]; omega
        · by_cases hc : b < 0x20
          · rw [stepVerdict_control off b rest hc] at h; cases h
          · by_cases ha : b < 0x80
            · rw [stepVerdict_ascii off b rest hc ha hq hs] at h
              cases h
              simp only [List.length_cons]; omega
            · rw [stepVerdict_nonascii off b rest hc ha hq hs] at h; cases h

/-! ## Fuel stability

Above the input's own length the fuel is irrelevant: the scan has finished
before it can run out.
-/

/-- Extra fuel above the input's length plus one changes nothing. -/
theorem scanVerdictFromFuel_stable (k fuel : Nat) (off : Nat) (l : List Nat)
    (h : l.length + 1 ≤ fuel) :
    scanVerdictFromFuel (fuel + k) off l = scanVerdictFromFuel fuel off l := by
  induction fuel generalizing off l with
  | zero => omega
  | succ fuel ih =>
      show scanVerdictFromFuel (fuel + 1 + k) off l = scanVerdictFromFuel (fuel + 1) off l
      rw [show fuel + 1 + k = (fuel + k) + 1 from by omega]
      rw [scanVerdictFromFuel_succ (fuel + k) off l,
        scanVerdictFromFuel_succ fuel off l]
      cases hs : stepVerdict off l with
      | cont off' rest' =>
          show scanVerdictFromFuel (fuel + k) off' rest' =
            scanVerdictFromFuel fuel off' rest'
          exact ih off' rest' (by
            have := stepVerdict_cont_lt off l off' rest' hs
            omega)
      | reject r o => rfl
      | ended => rfl
      | ok rest => rfl

/-! ## Byte-view and cancellation helpers -/

/-- The byte view of the empty list is the empty byte string. -/
theorem bytesOf_nil : bytesOf ([] : List Nat) = (ByteString.empty : Bytes) := by
  apply ByteString.eq_empty_of_data_toList
  rfl

/-- The byte view's list view is the `UInt8.ofNat` map of the source. -/
theorem bytesOf_data_toList (l : List Nat) :
    (bytesOf l).data.toList = l.map UInt8.ofNat := by
  rfl

/-- The byte view has the source's length. -/
theorem bytesOf_length (l : List Nat) : (bytesOf l).length = l.length := by
  rw [ByteString.length_eq_size, bytesOf, ByteString.size_literal, List.length_map]

/-- Byte-string cons is injective in both arguments. -/
theorem cons_inj {b b' : UInt8} {bs bs' : Bytes} (h : b +: bs = b' +: bs') :
    b = b' ∧ bs = bs' := by
  have hd := congrArg (fun bs : Bytes => bs.data.toList) h
  simp only [ByteString.data_toList_cons] at hd
  injection hd with hb hrest
  exact ⟨hb, ByteString.eq_of_data_toList_eq hrest⟩

/-- The accepting continuation rejects a noncharacter before its result is read. -/
theorem okCons_nc {off c : Nat} (hnc : IsNoncharacter c = true)
    (r : Except ScanError (List Nat × Bytes)) :
    okCons off c r = .error (.noncharacter off) := by
  simp [okCons, hnc]

/-- With an allowed character, the continuation accepts exactly when its body does,
and the remainder is unchanged. -/
theorem okCons_ok_iff {off c : Nat} {r : Except ScanError (List Nat × Bytes)} {fin : Bytes}
    (hnc : IsNoncharacter c = false) :
    (∃ cs, okCons off c r = .ok (cs, fin)) ↔ (∃ cs, r = .ok (cs, fin)) := by
  constructor
  · rintro ⟨cs, h⟩
    unfold okCons at h
    rw [if_neg (by simp [hnc])] at h
    cases r with
    | error e => simp at h
    | ok p =>
        obtain ⟨cs', fin'⟩ := p
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        exact ⟨cs', by rw [h.2]⟩
  · rintro ⟨cs, h⟩
    refine ⟨c :: cs, ?_⟩
    unfold okCons
    rw [if_neg (by simp [hnc]), h]

/-- The Nat hex digit `0x22` is not a hex digit. -/
theorem hexVal_quote : hexVal 0x22 = none := by decide

/-- A four-digit hex value with `0x22` among its digits is `none`. -/
theorem hex4Nat_none_of_quote {a b c d : Nat}
    (h : (0x22 : Nat) ∈ [a, b, c, d]) : hex4Nat a b c d = none := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · subst h; cases h1 : hexVal b <;> cases h2 : hexVal c <;> cases h3 : hexVal d <;>
      simp [hex4Nat, hexVal_quote, h1, h2, h3]
  · subst h; cases h1 : hexVal a <;> cases h2 : hexVal c <;> cases h3 : hexVal d <;>
      simp [hex4Nat, hexVal_quote, h1, h2, h3]
  · subst h; cases h1 : hexVal a <;> cases h2 : hexVal b <;> cases h3 : hexVal d <;>
      simp [hex4Nat, hexVal_quote, h1, h2, h3]
  · subst h; cases h1 : hexVal a <;> cases h2 : hexVal b <;> cases h3 : hexVal c <;>
      simp [hex4Nat, hexVal_quote, h1, h2, h3]

/-- A Nat hex digit's value is below sixteen. -/
private theorem hexVal_lt_aux {b x : Nat} (h : hexVal b = some x) : x < 16 := by
  unfold hexVal at h
  by_cases h1 : 0x30 ≤ b ∧ b ≤ 0x39
  · rw [if_pos h1] at h
    obtain ⟨_, _⟩ := h1
    injection h with hx
    omega
  · rw [if_neg h1] at h
    by_cases h2 : 0x41 ≤ b ∧ b ≤ 0x46
    · rw [if_pos h2] at h
      obtain ⟨_, _⟩ := h2
      injection h with hx
      omega
    · rw [if_neg h2] at h
      by_cases h3 : 0x61 ≤ b ∧ b ≤ 0x66
      · rw [if_pos h3] at h
        obtain ⟨_, _⟩ := h3
        injection h with hx
        omega
      · rw [if_neg h3] at h
        simp at h

/-- A four-digit Nat hex value is a code unit. -/
theorem hex4Nat_le {a b c d n : Nat} (h : hex4Nat a b c d = some n) : n ≤ 0xFFFF := by
  unfold hex4Nat at h
  split at h
  · rename_i x y z w hx hy hz hw
    injection h with hn
    subst hn
    have hx' := hexVal_lt_aux hx
    have hy' := hexVal_lt_aux hy
    have hz' := hexVal_lt_aux hz
    have hw' := hexVal_lt_aux hw
    omega
  · simp at h

/-- A four-digit hex value that is not `none` is `some`. -/
theorem hex4Nat_some_of_ne_none {a b c d : Nat} (h : hex4Nat a b c d ≠ none) :
    ∃ n, hex4Nat a b c d = some n := by
  cases hx : hex4Nat a b c d with
  | none => exact absurd hx h
  | some n => exact ⟨n, rfl⟩

/-- Every digit of a four-digit hex value is neither the quote nor the backslash. -/
theorem hex4Nat_digit_ne {a b c d n : Nat} (h : hex4Nat a b c d = some n) :
    (a ≠ 0x22 ∧ a ≠ 0x5C) ∧ (b ≠ 0x22 ∧ b ≠ 0x5C) ∧
      (c ≠ 0x22 ∧ c ≠ 0x5C) ∧ (d ≠ 0x22 ∧ d ≠ 0x5C) := by
  cases ha : hexVal a with
  | none => simp [hex4Nat, ha] at h
  | some x =>
    cases hb : hexVal b with
    | none => simp [hex4Nat, ha, hb] at h
    | some y =>
      cases hc : hexVal c with
      | none => simp [hex4Nat, ha, hb, hc] at h
      | some z =>
        cases hd : hexVal d with
        | none => simp [hex4Nat, ha, hb, hc, hd] at h
        | some w => exact ⟨hexVal_ne ha, hexVal_ne hb, hexVal_ne hc, hexVal_ne hd⟩

/-- The reference hex digit `0x22` is not a hex digit. -/
theorem HexVal_quote : HexVal (0x22 : UInt8) = none := by decide

/-- A reference four-digit hex value with `0x22` among its digits is `none`. -/
theorem Hex4_none_of_quote {a b c d : UInt8}
    (h : (0x22 : UInt8) ∈ [a, b, c, d]) : Hex4 a b c d = none := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · subst h; cases h1 : HexVal b <;> cases h2 : HexVal c <;> cases h3 : HexVal d <;>
      simp [Hex4, HexVal_quote, h1, h2, h3]
  · subst h; cases h1 : HexVal a <;> cases h2 : HexVal c <;> cases h3 : HexVal d <;>
      simp [Hex4, HexVal_quote, h1, h2, h3]
  · subst h; cases h1 : HexVal a <;> cases h2 : HexVal b <;> cases h3 : HexVal d <;>
      simp [Hex4, HexVal_quote, h1, h2, h3]
  · subst h; cases h1 : HexVal a <;> cases h2 : HexVal b <;> cases h3 : HexVal c <;>
      simp [Hex4, HexVal_quote, h1, h2, h3]

/-- Four Nat bytes' byte view, split off its four heads. -/
theorem bytesOf_cons4 (a b c d : Nat) (rest : List Nat) :
    bytesOf (a :: b :: c :: d :: rest) =
      UInt8.ofNat a +: UInt8.ofNat b +: UInt8.ofNat c +: UInt8.ofNat d +: bytesOf rest := by
  simp only [bytesOf_cons]

private theorem ofNat_22 : UInt8.ofNat 0x22 = (0x22 : UInt8) := by decide
private theorem ofNat_5C : UInt8.ofNat 0x5C = (0x5C : UInt8) := by decide
private theorem ofNat_75 : UInt8.ofNat 0x75 = (0x75 : UInt8) := by decide

/-- A `\u` escape whose four-digit window is cut by the closing quote refuses. -/
theorem scanCharsFrom_uchar_short (off : Nat) (rest1 tail : List Nat)
    (hlen : rest1.length < 4) :
    ∃ e : ScanError,
      scanCharsFrom off (0x5C +: 0x75 +: bytesOf (rest1 ++ 0x22 :: tail)) = .error e := by
  cases rest1 with
  | nil =>
      cases tail with
      | nil =>
          refine ⟨.ended, ?_⟩
          show scanCharsFrom off (0x5C +: 0x75 +: bytesOf [0x22]) = .error .ended
          exact scanCharsFrom_uchar_ended off (bytesOf [0x22]) (by rw [bytesOf_length]; simp)
      | cons t0 tl =>
          cases tl with
          | nil =>
              refine ⟨.ended, ?_⟩
              show scanCharsFrom off (0x5C +: 0x75 +: bytesOf [0x22, t0]) = .error .ended
              exact scanCharsFrom_uchar_ended off (bytesOf [0x22, t0])
                (by rw [bytesOf_length]; simp)
          | cons t1 tl2 =>
              cases tl2 with
              | nil =>
                  refine ⟨.ended, ?_⟩
                  show scanCharsFrom off (0x5C +: 0x75 +: bytesOf [0x22, t0, t1]) =
                    .error .ended
                  exact scanCharsFrom_uchar_ended off (bytesOf [0x22, t0, t1])
                    (by rw [bytesOf_length]; simp)
              | cons t2 ts =>
                  refine ⟨.badEscape (off + 2), ?_⟩
                  show scanCharsFrom off
                    (0x5C +: 0x75 +: bytesOf (0x22 :: t0 :: t1 :: t2 :: ts)) =
                    .error (.badEscape (off + 2))
                  rw [bytesOf_cons4, ofNat_22]
                  exact scanCharsFrom_uchar_badHex off (0x22) (UInt8.ofNat t0) (UInt8.ofNat t1)
                    (UInt8.ofNat t2) (bytesOf ts) (Hex4_none_of_quote (by simp))
  | cons a r1 =>
      cases r1 with
      | nil =>
          cases tail with
          | nil =>
              refine ⟨.ended, ?_⟩
              show scanCharsFrom off (0x5C +: 0x75 +: bytesOf [a, 0x22]) = .error .ended
              exact scanCharsFrom_uchar_ended off (bytesOf [a, 0x22])
                (by rw [bytesOf_length]; simp)
          | cons t0 tl =>
              cases tl with
              | nil =>
                  refine ⟨.ended, ?_⟩
                  show scanCharsFrom off (0x5C +: 0x75 +: bytesOf [a, 0x22, t0]) =
                    .error .ended
                  exact scanCharsFrom_uchar_ended off (bytesOf [a, 0x22, t0])
                    (by rw [bytesOf_length]; simp)
              | cons t1 ts =>
                  refine ⟨.badEscape (off + 2), ?_⟩
                  show scanCharsFrom off
                    (0x5C +: 0x75 +: bytesOf (a :: 0x22 :: t0 :: t1 :: ts)) =
                    .error (.badEscape (off + 2))
                  rw [bytesOf_cons4, ofNat_22]
                  exact scanCharsFrom_uchar_badHex off (UInt8.ofNat a) (0x22) (UInt8.ofNat t0)
                    (UInt8.ofNat t1) (bytesOf ts) (Hex4_none_of_quote (by simp))
      | cons b r2 =>
          cases r2 with
          | nil =>
              cases tail with
              | nil =>
                  refine ⟨.ended, ?_⟩
                  show scanCharsFrom off (0x5C +: 0x75 +: bytesOf [a, b, 0x22]) =
                    .error .ended
                  exact scanCharsFrom_uchar_ended off (bytesOf [a, b, 0x22])
                    (by rw [bytesOf_length]; simp)
              | cons t0 ts =>
                  refine ⟨.badEscape (off + 2), ?_⟩
                  show scanCharsFrom off
                    (0x5C +: 0x75 +: bytesOf (a :: b :: 0x22 :: t0 :: ts)) =
                    .error (.badEscape (off + 2))
                  rw [bytesOf_cons4, ofNat_22]
                  exact scanCharsFrom_uchar_badHex off (UInt8.ofNat a) (UInt8.ofNat b) (0x22)
                    (UInt8.ofNat t0) (bytesOf ts) (Hex4_none_of_quote (by simp))
          | cons c r3 =>
              cases r3 with
              | nil =>
                  refine ⟨.badEscape (off + 2), ?_⟩
                  show scanCharsFrom off
                    (0x5C +: 0x75 +: bytesOf (a :: b :: c :: 0x22 :: tail)) =
                    .error (.badEscape (off + 2))
                  rw [bytesOf_cons4, ofNat_22]
                  exact scanCharsFrom_uchar_badHex off (UInt8.ofNat a) (UInt8.ofNat b)
                    (UInt8.ofNat c) (0x22) (bytesOf tail) (Hex4_none_of_quote (by simp))
              | cons d r4 =>
                  exact absurd hlen (by simp only [List.length_cons]; omega)

/-- A byte string's cons length. -/
theorem cons_length (a : UInt8) (bs : Bytes) : (a +: bs).length = bs.length + 1 := by
  simp [ByteString.cons, ByteString.length_eq_size, ByteString.size_literal, Array.length_toList]

private theorem ofNat_ne_lit {z c : Nat} (hz : z ≠ c) (hc : c < 256) (hb : z < 256) :
    UInt8.ofNat z ≠ UInt8.ofNat c := ofNat_ne hb hc hz

/-- A joined-pair low window whose four digits are cut by the closing quote refuses. -/
theorem scanCharsFrom_pair_low (off : Nat) (h0 h1 h2 h3 : UInt8) (hi : Nat)
    (hx : Hex4 h0 h1 h2 h3 = some hi) (hhi : 0xD800 ≤ hi ∧ hi ≤ 0xDBFF)
    (pre tail : List Nat) (hlen : pre.length < 4) :
    ∃ e : ScanError,
      scanCharsFrom off (0x5C +: 0x75 +: h0 +: h1 +: h2 +: h3 +:
        0x5C +: 0x75 +: bytesOf (pre ++ 0x22 :: tail)) = .error e := by
  by_cases hshort : (0x5C +: 0x75 +: bytesOf (pre ++ 0x22 :: tail) : Bytes).length < 6
  · exact ⟨.unpairedSurrogate off, scanCharsFrom_pair_ended off h0 h1 h2 h3
      (0x5C +: 0x75 +: bytesOf (pre ++ 0x22 :: tail)) hi hx hhi hshort⟩
  · cases pre with
    | nil =>
        cases tail with
        | nil =>
            exact absurd (by rw [cons_length, cons_length, bytesOf_length]; simp) hshort
        | cons t0 tl =>
            cases tl with
            | nil =>
                exact absurd (by rw [cons_length, cons_length, bytesOf_length]; simp) hshort
            | cons t1 tl2 =>
                cases tl2 with
                | nil =>
                    exact absurd (by rw [cons_length, cons_length, bytesOf_length]; simp) hshort
                | cons t2 ts =>
                    refine ⟨.badEscape (off + 8), ?_⟩
                    show scanCharsFrom off (0x5C +: 0x75 +: h0 +: h1 +: h2 +: h3 +:
                      0x5C +: 0x75 +: bytesOf (0x22 :: t0 :: t1 :: t2 :: ts)) =
                      .error (.badEscape (off + 8))
                    rw [bytesOf_cons4, ofNat_22]
                    exact scanCharsFrom_pair_badHex off h0 h1 h2 h3 (0x22) (UInt8.ofNat t0)
                      (UInt8.ofNat t1) (UInt8.ofNat t2) (bytesOf ts) hi hx hhi
                      (Hex4_none_of_quote (by simp))
    | cons a r1 =>
        cases r1 with
        | nil =>
            cases tail with
            | nil =>
                exact absurd (by rw [cons_length, cons_length, bytesOf_length]; simp) hshort
            | cons t0 tl =>
                cases tl with
                | nil =>
                    exact absurd (by rw [cons_length, cons_length, bytesOf_length]; simp) hshort
                | cons t1 ts =>
                    refine ⟨.badEscape (off + 8), ?_⟩
                    show scanCharsFrom off (0x5C +: 0x75 +: h0 +: h1 +: h2 +: h3 +:
                      0x5C +: 0x75 +: bytesOf (a :: 0x22 :: t0 :: t1 :: ts)) =
                      .error (.badEscape (off + 8))
                    rw [bytesOf_cons4, ofNat_22]
                    exact scanCharsFrom_pair_badHex off h0 h1 h2 h3 (UInt8.ofNat a) (0x22)
                      (UInt8.ofNat t0) (UInt8.ofNat t1) (bytesOf ts) hi hx hhi
                      (Hex4_none_of_quote (by simp))
        | cons b r2 =>
            cases r2 with
            | nil =>
                cases tail with
                | nil =>
                    exact absurd (by rw [cons_length, cons_length, bytesOf_length]; simp) hshort
                | cons t0 ts =>
                    refine ⟨.badEscape (off + 8), ?_⟩
                    show scanCharsFrom off (0x5C +: 0x75 +: h0 +: h1 +: h2 +: h3 +:
                      0x5C +: 0x75 +: bytesOf (a :: b :: 0x22 :: t0 :: ts)) =
                      .error (.badEscape (off + 8))
                    rw [bytesOf_cons4, ofNat_22]
                    exact scanCharsFrom_pair_badHex off h0 h1 h2 h3 (UInt8.ofNat a)
                      (UInt8.ofNat b) (0x22) (UInt8.ofNat t0) (bytesOf ts) hi hx hhi
                      (Hex4_none_of_quote (by simp))
            | cons c r3 =>
                cases r3 with
                | nil =>
                    refine ⟨.badEscape (off + 8), ?_⟩
                    show scanCharsFrom off (0x5C +: 0x75 +: h0 +: h1 +: h2 +: h3 +:
                      0x5C +: 0x75 +: bytesOf (a :: b :: c :: 0x22 :: tail)) =
                      .error (.badEscape (off + 8))
                    rw [bytesOf_cons4, ofNat_22]
                    exact scanCharsFrom_pair_badHex off h0 h1 h2 h3 (UInt8.ofNat a)
                      (UInt8.ofNat b) (UInt8.ofNat c) (0x22) (bytesOf tail) hi hx hhi
                      (Hex4_none_of_quote (by simp))
                | cons d r4 =>
                    exact absurd hlen (by simp only [List.length_cons]; omega)

/-- A joined pair whose body window does not have the six-byte shape refuses. -/
theorem scanCharsFrom_pair_fail (off : Nat) (h0 h1 h2 h3 : UInt8) (hi : Nat)
    (hx : Hex4 h0 h1 h2 h3 = some hi) (hhi : 0xD800 ≤ hi ∧ hi ≤ 0xDBFF)
    (rest2 tail : List Nat)
    (hbound : ∀ j, j < rest2.length → rest2.getD j 0 < 0x80)
    (hfail : ∀ l0 l1 l2 l3 rest3, rest2 ≠ 0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3) :
    ∃ e : ScanError,
      scanCharsFrom off (0x5C +: 0x75 +: h0 +: h1 +: h2 +: h3 +:
        bytesOf (rest2 ++ 0x22 :: tail)) = .error e := by
  cases rest2 with
  | nil =>
      simp only [List.nil_append, bytesOf_cons]
      rw [ofNat_22]
      exact ⟨_, scanCharsFrom_pair_noEscape off h0 h1 h2 h3 (0x22) (bytesOf tail) hi hx hhi
        (by decide)⟩
  | cons z0 r1 =>
      by_cases hz0 : z0 = 0x5C
      · subst hz0
        cases r1 with
        | nil =>
            simp only [List.cons_append, List.nil_append, bytesOf_cons]
            rw [ofNat_5C, ofNat_22]
            exact ⟨_, scanCharsFrom_pair_noU off h0 h1 h2 h3 (0x22) (bytesOf tail) hi hx hhi
              (by decide)⟩
        | cons z1 r2 =>
            by_cases hz1 : z1 = 0x75
            · subst hz1
              simp only [List.cons_append, bytesOf_cons]
              rw [ofNat_5C, ofNat_75]
              cases r2 with
              | nil =>
                  exact scanCharsFrom_pair_low off h0 h1 h2 h3 hi hx hhi [] tail (by simp)
              | cons l0 r2' =>
                  cases r2' with
                  | nil =>
                      exact scanCharsFrom_pair_low off h0 h1 h2 h3 hi hx hhi [l0] tail
                        (by simp)
                  | cons l1 r2'' =>
                      cases r2'' with
                      | nil =>
                          exact scanCharsFrom_pair_low off h0 h1 h2 h3 hi hx hhi [l0, l1] tail
                            (by simp)
                      | cons l2 r2''' =>
                          cases r2''' with
                          | nil =>
                              exact scanCharsFrom_pair_low off h0 h1 h2 h3 hi hx hhi
                                [l0, l1, l2] tail (by simp)
                          | cons l3 r2'''' =>
                              exact absurd rfl (hfail l0 l1 l2 l3 r2'''')
            · have hz1' : UInt8.ofNat z1 ≠ (0x75 : UInt8) := by
                rw [← ofNat_75]
                exact ofNat_ne_lit hz1 (by decide) (by
                  have h := hbound 1 (by simp only [List.length_cons]; omega)
                  simp only [List.getD_cons_succ, List.getD_cons_zero] at h
                  omega)
              simp only [List.cons_append, bytesOf_cons]
              rw [ofNat_5C]
              exact ⟨_, scanCharsFrom_pair_noU off h0 h1 h2 h3 (UInt8.ofNat z1)
                (bytesOf (r2 ++ 0x22 :: tail)) hi hx hhi hz1'⟩
      · have hz0' : UInt8.ofNat z0 ≠ (0x5C : UInt8) := by
          rw [← ofNat_5C]
          exact ofNat_ne_lit hz0 (by decide) (by
            have h := hbound 0 (by simp only [List.length_cons]; omega)
            simp only [List.getD_cons_zero] at h
            omega)
        simp only [List.cons_append, bytesOf_cons]
        exact ⟨_, scanCharsFrom_pair_noEscape off h0 h1 h2 h3 (UInt8.ofNat z0)
          (bytesOf (r1 ++ 0x22 :: tail)) hi hx hhi hz0'⟩

/-! ## Body walk shape -/

/-- A body walks as complete units: no raw quote, and every backslash has its
following byte inside the body. -/
def BodyShape : List Nat → Prop
  | [] => True
  | b :: rest =>
      if b = 0x22 then False
      else if b = 0x5C then
        match rest with
        | [] => False
        | _ :: rest1 => BodyShape rest1
      else BodyShape rest

theorem BodyShape_quote {rest : List Nat} (h : BodyShape (0x22 :: rest)) : False := by
  unfold BodyShape at h
  simpa using h

theorem BodyShape_dangling (h : BodyShape [0x5C]) : False := by
  unfold BodyShape at h
  simpa using h

theorem BodyShape_ordinary {b : Nat} {rest : List Nat} (h : BodyShape (b :: rest))
    (hq : b ≠ 0x22) (hs : b ≠ 0x5C) : BodyShape rest := by
  unfold BodyShape at h
  simpa [hq, hs] using h

theorem BodyShape_escape {e : Nat} {rest1 : List Nat}
    (h : BodyShape (0x5C :: e :: rest1)) : BodyShape rest1 := by
  unfold BodyShape at h
  simpa using h

theorem BodyShape_skip4 {a b c d : Nat} {rest : List Nat}
    (h : BodyShape (a :: b :: c :: d :: rest))
    (ha : a ≠ 0x22) (ha' : a ≠ 0x5C) (hb : b ≠ 0x22) (hb' : b ≠ 0x5C)
    (hc : c ≠ 0x22) (hc' : c ≠ 0x5C) (hd : d ≠ 0x22) (hd' : d ≠ 0x5C) :
    BodyShape rest :=
  BodyShape_ordinary (BodyShape_ordinary (BodyShape_ordinary
    (BodyShape_ordinary h ha ha') hb hb') hc hc') hd hd'

/-- A high-surrogate window that does not have the pair shape is a lone surrogate. -/
theorem bodyVerdictFrom_pair_fail {h0 h1 h2 h3 hi : Nat} {rest2 : List Nat} {p : Nat}
    (hx : hex4Nat h0 h1 h2 h3 = some hi) (hhi : 0xD800 ≤ hi ∧ hi ≤ 0xDBFF)
    (hfail : ∀ l0 l1 l2 l3 rest3, rest2 ≠ 0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3) :
    bodyVerdictFrom (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 :: rest2) p =
      some (.unpairedSurrogate, p) := by
  cases rest2 with
  | nil => simp [bodyVerdictFrom, isEscByte, hx, hhi]
  | cons z0 r1 => cases r1 with
    | nil => simp [bodyVerdictFrom, isEscByte, hx, hhi]
    | cons z1 r2 => cases r2 with
      | nil => simp [bodyVerdictFrom, isEscByte, hx, hhi]
      | cons z2 r3 => cases r3 with
        | nil => simp [bodyVerdictFrom, isEscByte, hx, hhi]
        | cons z3 r4 => cases r4 with
          | nil => simp [bodyVerdictFrom, isEscByte, hx, hhi]
          | cons z4 r5 => cases r5 with
            | nil => simp [bodyVerdictFrom, isEscByte, hx, hhi]
            | cons z5 r6 =>
                by_cases hz0 : z0 = 0x5C
                · subst hz0
                  by_cases hz1 : z1 = 0x75
                  · subst hz1
                    exact absurd rfl (hfail z2 z3 z4 z5 r6)
                  · simp [bodyVerdictFrom, isEscByte, hx, hhi, hz1]
                · simp [bodyVerdictFrom, isEscByte, hx, hhi, hz0]

/-! ## The body-scan equivalence -/

private theorem bytesOf_body_one (b : Nat) (rest tail : List Nat) :
    bytesOf ((b :: rest) ++ 0x22 :: tail) =
      UInt8.ofNat b +: bytesOf (rest ++ 0x22 :: tail) := by
  simp only [List.cons_append, bytesOf_cons]

private theorem bytesOf_body_two (a b : Nat) (rest tail : List Nat) :
    bytesOf ((a :: b :: rest) ++ 0x22 :: tail) =
      UInt8.ofNat a +: UInt8.ofNat b +: bytesOf (rest ++ 0x22 :: tail) := by
  simp only [List.cons_append, bytesOf_cons]

private theorem bytesOf_body_esc (rest tail : List Nat) :
    bytesOf ((0x5C :: 0x75 :: rest) ++ 0x22 :: tail) =
      (0x5C : UInt8) +: 0x75 +: bytesOf (rest ++ 0x22 :: tail) := by
  simp only [List.cons_append, bytesOf_cons, ofNat_5C, ofNat_75]

private theorem bytesOf_body_u (h0 h1 h2 h3 : Nat) (rest tail : List Nat) :
    bytesOf ((0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 :: rest) ++ 0x22 :: tail) =
      (0x5C : UInt8) +: 0x75 +: UInt8.ofNat h0 +: UInt8.ofNat h1 +: UInt8.ofNat h2 +:
        UInt8.ofNat h3 +: bytesOf (rest ++ 0x22 :: tail) := by
  simp only [List.cons_append, bytesOf_cons, ofNat_5C, ofNat_75]

private theorem bytesOf_pair_rest (l0 l1 l2 l3 : Nat) (rest3 tail : List Nat) :
    bytesOf ((0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3) ++ 0x22 :: tail) =
      (0x5C : UInt8) +: 0x75 +: UInt8.ofNat l0 +: UInt8.ofNat l1 +: UInt8.ofNat l2 +:
        UInt8.ofNat l3 +: bytesOf (rest3 ++ 0x22 :: tail) := by
  simp only [List.cons_append, bytesOf_cons, ofNat_5C, ofNat_75]

private theorem bytesOf_body_pair (h0 h1 h2 h3 l0 l1 l2 l3 : Nat)
    (rest3 tail : List Nat) :
    bytesOf ((0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 ::
        0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3) ++ 0x22 :: tail) =
      (0x5C : UInt8) +: 0x75 +: UInt8.ofNat h0 +: UInt8.ofNat h1 +: UInt8.ofNat h2 +:
        UInt8.ofNat h3 +: (0x5C : UInt8) +: 0x75 +: UInt8.ofNat l0 +:
        UInt8.ofNat l1 +: UInt8.ofNat l2 +: UInt8.ofNat l3 +:
        bytesOf (rest3 ++ 0x22 :: tail) := by
  simp only [List.cons_append, bytesOf_cons, ofNat_5C, ofNat_75]

/-- On a shaped body, the validator accepts exactly when the scanner accepts at
the closing quote, and every accepting scan stops after that quote. -/
theorem bodyVerdict_scanChars_aux :
    ∀ (n : Nat) (body : List Nat), body.length = n →
      ∀ (tail : List Nat) (p off : Nat),
        (∀ j, j < body.length → body.getD j 0 < 0x80) →
        BodyShape body →
        (bodyVerdictFrom body p = none ↔
          ∃ cs : List Nat,
            scanCharsFrom off (bytesOf (body ++ 0x22 :: tail)) = .ok (cs, bytesOf tail)) ∧
        (∀ (cs : List Nat) (rest : Bytes),
          scanCharsFrom off (bytesOf (body ++ 0x22 :: tail)) = .ok (cs, rest) →
            rest = bytesOf tail) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro body hlen tail p off hbody hshape
    cases body with
    | nil =>
        constructor
        · constructor
          · intro _
            exact ⟨[], by
              rw [List.nil_append, bytesOf_cons, ofNat_22]
              exact scanCharsFrom_quote off (bytesOf tail)⟩
          · rintro ⟨cs, _⟩
            rfl
        · intro cs rest h
          rw [List.nil_append, bytesOf_cons, ofNat_22, scanCharsFrom_quote] at h
          injection h with hpair
          injection hpair with _ hrest
          exact hrest.symm
    | cons hd tl =>
        by_cases hq : hd = 0x22
        · subst hq
          exact (BodyShape_quote hshape).elim
        · by_cases hs : hd = 0x5C
          · subst hs
            cases tl with
            | nil => exact (BodyShape_dangling hshape).elim
            | cons e r1 =>
                have hshape_r1 : BodyShape r1 := BodyShape_escape hshape
                have hbody_r1 : ∀ j, j < r1.length → r1.getD j 0 < 0x80 := by
                  intro j hj
                  have := hbody (j + 2) (by simp only [List.length_cons]; omega)
                  simpa using this
                have hlt_r1 : r1.length < n := by
                  simp only [List.length_cons] at hlen ⊢
                  omega
                cases hes : isEscByte e with
                | true =>
                    have he80 : e < 0x80 := by
                      have := hbody 1 (by simp only [List.length_cons]; omega)
                      simpa using this
                    obtain ⟨c, hv⟩ := (escVal_iff he80).mp hes
                    have hnc : IsNoncharacter c = false := escVal_noncharacter hv
                    have ih_r1 := ih r1.length hlt_r1 r1 rfl tail (p + 2) (off + 2)
                      hbody_r1 hshape_r1
                    constructor
                    · constructor
                      · intro hb
                        rw [bodyVerdictFrom_simple e r1 p hes] at hb
                        obtain ⟨cs, hcs⟩ := (ih_r1.1).mp hb
                        rw [bytesOf_body_two, ofNat_5C]
                        rw [scanCharsFrom_escape off (UInt8.ofNat e)
                          (bytesOf (r1 ++ 0x22 :: tail)) c hv]
                        exact (okCons_ok_iff hnc).mpr ⟨cs, hcs⟩
                      · rintro ⟨cs, hcs⟩
                        rw [bytesOf_body_two, ofNat_5C] at hcs
                        rw [scanCharsFrom_escape off (UInt8.ofNat e)
                          (bytesOf (r1 ++ 0x22 :: tail)) c hv] at hcs
                        obtain ⟨cs', hcs'⟩ := (okCons_ok_iff hnc).mp ⟨cs, hcs⟩
                        rw [bodyVerdictFrom_simple e r1 p hes]
                        exact (ih_r1.1).mpr ⟨cs', hcs'⟩
                    · intro cs rest h
                      rw [bytesOf_body_two, ofNat_5C] at h
                      rw [scanCharsFrom_escape off (UInt8.ofNat e)
                        (bytesOf (r1 ++ 0x22 :: tail)) c hv] at h
                      obtain ⟨cs', hcs'⟩ := (okCons_ok_iff hnc (fin := rest)).mp ⟨cs, h⟩
                      exact ih_r1.2 cs' rest hcs'
                | false =>
                    have he80 : e < 0x80 := by
                      have := hbody 1 (by simp only [List.length_cons]; omega)
                      simpa using this
                    by_cases heu : e = 0x75
                    · subst heu
                      cases r1 with
                      | nil =>
                          obtain ⟨err, herr⟩ := scanCharsFrom_uchar_short off [] tail (by simp)
                          constructor
                          · constructor
                            · intro hb
                              rw [bodyVerdictFrom_uchar_ended [] p (by simp)] at hb
                              exact absurd hb (by simp)
                            · rintro ⟨cs, hcs⟩
                              rw [bytesOf_body_esc] at hcs
                              exact absurd hcs (by rw [herr]; simp)
                          · intro cs rest h
                            rw [bytesOf_body_esc] at h
                            exact absurd h (by rw [herr]; simp)
                      | cons h0 r1' =>
                        cases r1' with
                        | nil =>
                            obtain ⟨err, herr⟩ :=
                              scanCharsFrom_uchar_short off [h0] tail (by simp)
                            constructor
                            · constructor
                              · intro hb
                                rw [bodyVerdictFrom_uchar_ended [h0] p (by simp)] at hb
                                exact absurd hb (by simp)
                              · rintro ⟨cs, hcs⟩
                                rw [bytesOf_body_esc] at hcs
                                exact absurd hcs (by rw [herr]; simp)
                            · intro cs rest h
                              rw [bytesOf_body_esc] at h
                              exact absurd h (by rw [herr]; simp)
                        | cons h1 r1'' =>
                          cases r1'' with
                          | nil =>
                              obtain ⟨err, herr⟩ :=
                                scanCharsFrom_uchar_short off [h0, h1] tail (by simp)
                              constructor
                              · constructor
                                · intro hb
                                  rw [bodyVerdictFrom_uchar_ended [h0, h1] p (by simp)] at hb
                                  exact absurd hb (by simp)
                                · rintro ⟨cs, hcs⟩
                                  rw [bytesOf_body_esc] at hcs
                                  exact absurd hcs (by rw [herr]; simp)
                              · intro cs rest h
                                rw [bytesOf_body_esc] at h
                                exact absurd h (by rw [herr]; simp)
                          | cons h2 r1''' =>
                            cases r1''' with
                            | nil =>
                                obtain ⟨err, herr⟩ :=
                                  scanCharsFrom_uchar_short off [h0, h1, h2] tail (by simp)
                                constructor
                                · constructor
                                  · intro hb
                                    rw [bodyVerdictFrom_uchar_ended [h0, h1, h2] p
                                      (by simp)] at hb
                                    exact absurd hb (by simp)
                                  · rintro ⟨cs, hcs⟩
                                    rw [bytesOf_body_esc] at hcs
                                    exact absurd hcs (by rw [herr]; simp)
                                · intro cs rest h
                                  rw [bytesOf_body_esc] at h
                                  exact absurd h (by rw [herr]; simp)
                            | cons h3 rest2 =>
                                have hb2 : h0 < 0x80 := by
                                  have := hbody 2 (by simp only [List.length_cons]; omega)
                                  simpa using this
                                have hb3 : h1 < 0x80 := by
                                  have := hbody 3 (by simp only [List.length_cons]; omega)
                                  simpa using this
                                have hb4 : h2 < 0x80 := by
                                  have := hbody 4 (by simp only [List.length_cons]; omega)
                                  simpa using this
                                have hb5 : h3 < 0x80 := by
                                  have := hbody 5 (by simp only [List.length_cons]; omega)
                                  simpa using this
                                have hbody_rest2 : ∀ j, j < rest2.length →
                                    rest2.getD j 0 < 0x80 := by
                                  intro j hj
                                  have := hbody (j + 6) (by simp only [List.length_cons]; omega)
                                  simpa using this
                                have hlt_rest2 : rest2.length < n := by
                                  simp only [List.length_cons] at hlen ⊢
                                  omega
                                cases hxc : hex4Nat h0 h1 h2 h3 with
                                | none =>
                                    have hxU : Hex4 (UInt8.ofNat h0) (UInt8.ofNat h1)
                                        (UInt8.ofNat h2) (UInt8.ofNat h3) = none :=
                                      hex4Nat_none hb2 hb3 hb4 hb5 hxc
                                    constructor
                                    · constructor
                                      · intro hb
                                        rw [bodyVerdictFrom_uchar_badHex hxc] at hb
                                        exact absurd hb (by simp)
                                      · rintro ⟨cs, hcs⟩
                                        rw [bytesOf_body_u] at hcs
                                        rw [scanCharsFrom_uchar_badHex off (UInt8.ofNat h0)
                                          (UInt8.ofNat h1) (UInt8.ofNat h2) (UInt8.ofNat h3)
                                          (bytesOf (rest2 ++ 0x22 :: tail)) hxU] at hcs
                                        exact absurd hcs (by simp)
                                    · intro cs rest h
                                      rw [bytesOf_body_u] at h
                                      rw [scanCharsFrom_uchar_badHex off (UInt8.ofNat h0)
                                        (UInt8.ofNat h1) (UInt8.ofNat h2) (UInt8.ofNat h3)
                                        (bytesOf (rest2 ++ 0x22 :: tail)) hxU] at h
                                      exact absurd h (by simp)
                                | some c =>
                                    have hxU : Hex4 (UInt8.ofNat h0) (UInt8.ofNat h1)
                                        (UInt8.ofNat h2) (UInt8.ofNat h3) = some c :=
                                      (hex4Nat_iff (fun x hx => by
                                        simp at hx
                                        rcases hx with rfl | rfl | rfl | rfl
                                        · exact hb2
                                        · exact hb3
                                        · exact hb4
                                        · exact hb5)).mp hxc
                                    have hshape_rest2 : BodyShape rest2 := by
                                      obtain ⟨⟨ha22, ha5C⟩, ⟨hb22', hb5C⟩,
                                        ⟨hc22, hc5C⟩, ⟨hd22, hd5C⟩⟩ :=
                                        hex4Nat_digit_ne hxc
                                      exact BodyShape_skip4 hshape_r1 ha22 ha5C hb22' hb5C
                                        hc22 hc5C hd22 hd5C
                                    by_cases hhi : 0xD800 ≤ c ∧ c ≤ 0xDBFF
                                    · by_cases hshape2 : ∃ (l0 l1 l2 l3 : Nat) (rest3 : List Nat),
                                        rest2 = 0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3
                                      · obtain ⟨l0, l1, l2, l3, rest3, rfl⟩ := hshape2
                                        have hl8 : l0 < 0x80 := by
                                          have := hbody 8 (by simp only [List.length_cons]; omega)
                                          simpa using this
                                        have hl9 : l1 < 0x80 := by
                                          have := hbody 9 (by simp only [List.length_cons]; omega)
                                          simpa using this
                                        have hl10 : l2 < 0x80 := by
                                          have := hbody 10 (by simp only [List.length_cons]; omega)
                                          simpa using this
                                        have hl11 : l3 < 0x80 := by
                                          have := hbody 11 (by simp only [List.length_cons]; omega)
                                          simpa using this
                                        have hbody_rest3 : ∀ j, j < rest3.length →
                                            rest3.getD j 0 < 0x80 := by
                                          intro j hj
                                          have := hbody (j + 12)
                                            (by simp only [List.length_cons]; omega)
                                          simpa using this
                                        have hlt_rest3 : rest3.length < n := by
                                          simp only [List.length_cons] at hlen ⊢
                                          omega
                                        cases hy4 : hex4Nat l0 l1 l2 l3 with
                                        | none =>
                                            have hyU : Hex4 (UInt8.ofNat l0) (UInt8.ofNat l1)
                                                (UInt8.ofNat l2) (UInt8.ofNat l3) = none :=
                                              hex4Nat_none hl8 hl9 hl10 hl11 hy4
                                            constructor
                                            · constructor
                                              · intro hb
                                                rw [bodyVerdictFrom_pair_badHex hxc hhi hy4] at hb
                                                exact absurd hb (by simp)
                                              · rintro ⟨cs, hcs⟩
                                                rw [bytesOf_body_pair] at hcs
                                                rw [scanCharsFrom_pair_badHex off
                                                  (UInt8.ofNat h0) (UInt8.ofNat h1)
                                                  (UInt8.ofNat h2) (UInt8.ofNat h3)
                                                  (UInt8.ofNat l0) (UInt8.ofNat l1)
                                                  (UInt8.ofNat l2) (UInt8.ofNat l3)
                                                  (bytesOf (rest3 ++ 0x22 :: tail)) c
                                                  hxU hhi hyU] at hcs
                                                exact absurd hcs (by simp)
                                            · intro cs rest h
                                              rw [bytesOf_body_pair] at h
                                              rw [scanCharsFrom_pair_badHex off
                                                (UInt8.ofNat h0) (UInt8.ofNat h1)
                                                (UInt8.ofNat h2) (UInt8.ofNat h3)
                                                (UInt8.ofNat l0) (UInt8.ofNat l1)
                                                (UInt8.ofNat l2) (UInt8.ofNat l3)
                                                (bytesOf (rest3 ++ 0x22 :: tail)) c
                                                hxU hhi hyU] at h
                                              exact absurd h (by simp)
                                        | some lo =>
                                            by_cases hlo : 0xDC00 ≤ lo ∧ lo ≤ 0xDFFF
                                            · have hyU : Hex4 (UInt8.ofNat l0) (UInt8.ofNat l1)
                                                  (UInt8.ofNat l2) (UInt8.ofNat l3) = some lo :=
                                                (hex4Nat_iff (fun x hx => by
                                                  simp at hx
                                                  rcases hx with rfl | rfl | rfl | rfl
                                                  · exact hl8
                                                  · exact hl9
                                                  · exact hl10
                                                  · exact hl11)).mp hy4
                                              cases hnc : IsNoncharacter
                                                  (0x10000 + (c - 0xD800) * 0x400 +
                                                    (lo - 0xDC00)) with
                                              | true =>
                                                  constructor
                                                  · constructor
                                                    · intro hb
                                                      rw [bodyVerdictFrom_pair_noncharacter hxc hhi
                                                        hy4 hlo hnc] at hb
                                                      exact absurd hb (by simp)
                                                    · rintro ⟨cs, hcs⟩
                                                      rw [bytesOf_body_pair] at hcs
                                                      rw [scanCharsFrom_pair off
                                                        (UInt8.ofNat h0) (UInt8.ofNat h1)
                                                        (UInt8.ofNat h2) (UInt8.ofNat h3)
                                                        (UInt8.ofNat l0) (UInt8.ofNat l1)
                                                        (UInt8.ofNat l2) (UInt8.ofNat l3)
                                                        (bytesOf (rest3 ++ 0x22 :: tail)) c lo
                                                        (by decide) hxU hyU hhi hlo] at hcs
                                                      simp only [scanCons] at hcs
                                                      rw [okCons_nc hnc] at hcs
                                                      exact absurd hcs (by simp)
                                                  · intro cs rest h
                                                    rw [bytesOf_body_pair] at h
                                                    rw [scanCharsFrom_pair off
                                                      (UInt8.ofNat h0) (UInt8.ofNat h1)
                                                      (UInt8.ofNat h2) (UInt8.ofNat h3)
                                                      (UInt8.ofNat l0) (UInt8.ofNat l1)
                                                      (UInt8.ofNat l2) (UInt8.ofNat l3)
                                                      (bytesOf (rest3 ++ 0x22 :: tail)) c lo
                                                      (by decide) hxU hyU hhi hlo] at h
                                                    simp only [scanCons] at h
                                                    rw [okCons_nc hnc] at h
                                                    exact absurd h (by simp)
                                              | false =>
                                                  have ih_r3 := ih rest3.length hlt_rest3 rest3
                                                    rfl tail (p + 12) (off + 12) hbody_rest3
                                                    (by
                                                      obtain ⟨⟨ha22, ha5C⟩, ⟨hb22', hb5C⟩,
                                                        ⟨hc22, hc5C⟩, ⟨hd22, hd5C⟩⟩ :=
                                                        hex4Nat_digit_ne hy4
                                                      exact BodyShape_skip4
                                                        (BodyShape_escape hshape_rest2)
                                                        ha22 ha5C hb22' hb5C hc22 hc5C
                                                        hd22 hd5C)
                                                  constructor
                                                  · constructor
                                                    · intro hb
                                                      rw [bodyVerdictFrom_pair hxc hhi hy4 hlo
                                                        hnc] at hb
                                                      obtain ⟨cs, hcs⟩ := (ih_r3.1).mp hb
                                                      rw [bytesOf_body_pair]
                                                      rw [scanCharsFrom_pair off
                                                        (UInt8.ofNat h0) (UInt8.ofNat h1)
                                                        (UInt8.ofNat h2) (UInt8.ofNat h3)
                                                        (UInt8.ofNat l0) (UInt8.ofNat l1)
                                                        (UInt8.ofNat l2) (UInt8.ofNat l3)
                                                        (bytesOf (rest3 ++ 0x22 :: tail)) c lo
                                                        (by decide) hxU hyU hhi hlo]
                                                      exact (okCons_ok_iff hnc).mpr ⟨cs, hcs⟩
                                                    · rintro ⟨cs, hcs⟩
                                                      rw [bytesOf_body_pair] at hcs
                                                      rw [scanCharsFrom_pair off
                                                        (UInt8.ofNat h0) (UInt8.ofNat h1)
                                                        (UInt8.ofNat h2) (UInt8.ofNat h3)
                                                        (UInt8.ofNat l0) (UInt8.ofNat l1)
                                                        (UInt8.ofNat l2) (UInt8.ofNat l3)
                                                        (bytesOf (rest3 ++ 0x22 :: tail)) c lo
                                                        (by decide) hxU hyU hhi hlo] at hcs
                                                      obtain ⟨cs', hcs'⟩ :=
                                                        (okCons_ok_iff hnc).mp ⟨cs, hcs⟩
                                                      rw [bodyVerdictFrom_pair hxc hhi hy4 hlo
                                                        hnc]
                                                      exact (ih_r3.1).mpr ⟨cs', hcs'⟩
                                                  · intro cs rest h
                                                    rw [bytesOf_body_pair] at h
                                                    rw [scanCharsFrom_pair off
                                                      (UInt8.ofNat h0) (UInt8.ofNat h1)
                                                      (UInt8.ofNat h2) (UInt8.ofNat h3)
                                                      (UInt8.ofNat l0) (UInt8.ofNat l1)
                                                      (UInt8.ofNat l2) (UInt8.ofNat l3)
                                                      (bytesOf (rest3 ++ 0x22 :: tail)) c lo
                                                      (by decide) hxU hyU hhi hlo] at h
                                                    obtain ⟨cs', hcs'⟩ :=
                                                      (okCons_ok_iff hnc (fin := rest)).mp
                                                        ⟨cs, h⟩
                                                    exact ih_r3.2 cs' rest hcs'
                                            · have hyU : Hex4 (UInt8.ofNat l0) (UInt8.ofNat l1)
                                                  (UInt8.ofNat l2) (UInt8.ofNat l3) = some lo :=
                                                (hex4Nat_iff (fun x hx => by
                                                  simp at hx
                                                  rcases hx with rfl | rfl | rfl | rfl
                                                  · exact hl8
                                                  · exact hl9
                                                  · exact hl10
                                                  · exact hl11)).mp hy4
                                              constructor
                                              · constructor
                                                · intro hb
                                                  rw [bodyVerdictFrom_pair_badLow hxc hhi hy4
                                                    hlo] at hb
                                                  exact absurd hb (by simp)
                                                · rintro ⟨cs, hcs⟩
                                                  rw [bytesOf_body_pair] at hcs
                                                  rw [scanCharsFrom_pair_badLow off
                                                    (UInt8.ofNat h0) (UInt8.ofNat h1)
                                                    (UInt8.ofNat h2) (UInt8.ofNat h3)
                                                    (UInt8.ofNat l0) (UInt8.ofNat l1)
                                                    (UInt8.ofNat l2) (UInt8.ofNat l3)
                                                    (bytesOf (rest3 ++ 0x22 :: tail)) c lo
                                                    hxU hhi hyU hlo] at hcs
                                                  exact absurd hcs (by simp)
                                              · intro cs rest h
                                                rw [bytesOf_body_pair] at h
                                                rw [scanCharsFrom_pair_badLow off
                                                  (UInt8.ofNat h0) (UInt8.ofNat h1)
                                                  (UInt8.ofNat h2) (UInt8.ofNat h3)
                                                  (UInt8.ofNat l0) (UInt8.ofNat l1)
                                                  (UInt8.ofNat l2) (UInt8.ofNat l3)
                                                  (bytesOf (rest3 ++ 0x22 :: tail)) c lo
                                                  hxU hhi hyU hlo] at h
                                                exact absurd h (by simp)
                                      · have hfail : ∀ (l0 l1 l2 l3 : Nat) (rest3 : List Nat),
                                            rest2 ≠ 0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest3 :=
                                          fun l0 l1 l2 l3 rest3 heq =>
                                            hshape2 ⟨l0, l1, l2, l3, rest3, heq⟩
                                        have hbv := bodyVerdictFrom_pair_fail (p := p) hxc hhi hfail
                                        obtain ⟨err, herr⟩ := scanCharsFrom_pair_fail off
                                          (UInt8.ofNat h0) (UInt8.ofNat h1) (UInt8.ofNat h2)
                                          (UInt8.ofNat h3) c hxU hhi rest2 tail hbody_rest2 hfail
                                        constructor
                                        · constructor
                                          · intro hb
                                            rw [hbv] at hb
                                            exact absurd hb (by simp)
                                          · rintro ⟨cs, hcs⟩
                                            rw [bytesOf_body_u] at hcs
                                            exact absurd hcs (by rw [herr]; simp)
                                        · intro cs rest h
                                          rw [bytesOf_body_u] at h
                                          exact absurd h (by rw [herr]; simp)
                                    · by_cases hlo : 0xDC00 ≤ c ∧ c ≤ 0xDFFF
                                      · constructor
                                        · constructor
                                          · intro hb
                                            rw [bodyVerdictFrom_uchar_low hxc hhi hlo] at hb
                                            exact absurd hb (by simp)
                                          · rintro ⟨cs, hcs⟩
                                            rw [bytesOf_body_u] at hcs
                                            rw [scanCharsFrom_uchar_low off (UInt8.ofNat h0)
                                              (UInt8.ofNat h1) (UInt8.ofNat h2)
                                              (UInt8.ofNat h3)
                                              (bytesOf (rest2 ++ 0x22 :: tail)) c hxU hlo] at hcs
                                            exact absurd hcs (by simp)
                                        · intro cs rest h
                                          rw [bytesOf_body_u] at h
                                          rw [scanCharsFrom_uchar_low off (UInt8.ofNat h0)
                                            (UInt8.ofNat h1) (UInt8.ofNat h2)
                                            (UInt8.ofNat h3)
                                            (bytesOf (rest2 ++ 0x22 :: tail)) c hxU hlo] at h
                                          exact absurd h (by simp)
                                      · cases hnc : IsNoncharacter c with
                                        | true =>
                                            constructor
                                            · constructor
                                              · intro hb
                                                rw [bodyVerdictFrom_noncharacter hxc hhi hlo
                                                  hnc] at hb
                                                exact absurd hb (by simp)
                                              · rintro ⟨cs, hcs⟩
                                                rw [bytesOf_body_u] at hcs
                                                rw [scanCharsFrom_uchar off (UInt8.ofNat h0)
                                                  (UInt8.ofNat h1) (UInt8.ofNat h2)
                                                  (UInt8.ofNat h3)
                                                  (bytesOf (rest2 ++ 0x22 :: tail)) c
                                                  (by decide) hxU hhi hlo] at hcs
                                                simp only [scanCons] at hcs
                                                rw [okCons_nc hnc] at hcs
                                                exact absurd hcs (by simp)
                                            · intro cs rest h
                                              rw [bytesOf_body_u] at h
                                              rw [scanCharsFrom_uchar off (UInt8.ofNat h0)
                                                (UInt8.ofNat h1) (UInt8.ofNat h2)
                                                (UInt8.ofNat h3)
                                                (bytesOf (rest2 ++ 0x22 :: tail)) c
                                                (by decide) hxU hhi hlo] at h
                                              simp only [scanCons] at h
                                              rw [okCons_nc hnc] at h
                                              exact absurd h (by simp)
                                        | false =>
                                            have ih_r2 := ih rest2.length hlt_rest2 rest2 rfl
                                              tail (p + 6) (off + 6) hbody_rest2 hshape_rest2
                                            constructor
                                            · constructor
                                              · intro hb
                                                rw [bodyVerdictFrom_uchar hxc hhi hlo hnc] at hb
                                                obtain ⟨cs, hcs⟩ := (ih_r2.1).mp hb
                                                rw [bytesOf_body_u]
                                                rw [scanCharsFrom_uchar off (UInt8.ofNat h0)
                                                  (UInt8.ofNat h1) (UInt8.ofNat h2)
                                                  (UInt8.ofNat h3)
                                                  (bytesOf (rest2 ++ 0x22 :: tail)) c
                                                  (by decide) hxU hhi hlo]
                                                exact (okCons_ok_iff hnc).mpr ⟨cs, hcs⟩
                                              · rintro ⟨cs, hcs⟩
                                                rw [bytesOf_body_u] at hcs
                                                rw [scanCharsFrom_uchar off (UInt8.ofNat h0)
                                                  (UInt8.ofNat h1) (UInt8.ofNat h2)
                                                  (UInt8.ofNat h3)
                                                  (bytesOf (rest2 ++ 0x22 :: tail)) c
                                                  (by decide) hxU hhi hlo] at hcs
                                                obtain ⟨cs', hcs'⟩ :=
                                                  (okCons_ok_iff hnc).mp ⟨cs, hcs⟩
                                                rw [bodyVerdictFrom_uchar hxc hhi hlo hnc]
                                                exact (ih_r2.1).mpr ⟨cs', hcs'⟩
                                            · intro cs rest h
                                              rw [bytesOf_body_u] at h
                                              rw [scanCharsFrom_uchar off (UInt8.ofNat h0)
                                                (UInt8.ofNat h1) (UInt8.ofNat h2)
                                                (UInt8.ofNat h3)
                                                (bytesOf (rest2 ++ 0x22 :: tail)) c
                                                (by decide) hxU hhi hlo] at h
                                              obtain ⟨cs', hcs'⟩ :=
                                                (okCons_ok_iff hnc (fin := rest)).mp ⟨cs, h⟩
                                              exact ih_r2.2 cs' rest hcs'
                    · have hesc := escVal_none (by
                        have := hbody 1 (by simp only [List.length_cons]; omega)
                        simpa using this) hes
                      have hene : UInt8.ofNat e ≠ (0x75 : UInt8) := by
                        intro hh
                        apply heu
                        have := (ofNat_eq_toNat (b := e) (x := (0x75 : UInt8))
                          (by omega)).mp hh
                        simpa using this
                      constructor
                      · constructor
                        · intro hb
                          rw [bodyVerdictFrom_escape_bad e r1 p hes heu] at hb
                          exact absurd hb (by simp)
                        · rintro ⟨cs, hcs⟩
                          rw [bytesOf_body_two, ofNat_5C] at hcs
                          rw [scanCharsFrom_escape_bad off (UInt8.ofNat e)
                            (bytesOf (r1 ++ 0x22 :: tail)) hesc hene] at hcs
                          exact absurd hcs (by simp)
                      · intro cs rest h
                        rw [bytesOf_body_two, ofNat_5C] at h
                        rw [scanCharsFrom_escape_bad off (UInt8.ofNat e)
                          (bytesOf (r1 ++ 0x22 :: tail)) hesc hene] at h
                        exact absurd h (by simp)
          · by_cases hlt20 : hd < 0x20
            · constructor
              · constructor
                · intro hb
                  rw [bodyVerdictFrom_control hd tl p hlt20] at hb
                  exact absurd hb (by simp)
                · rintro ⟨cs, hcs⟩
                  rw [bytesOf_body_one] at hcs
                  rw [scanCharsFrom_control off (UInt8.ofNat hd)
                    (bytesOf (tl ++ 0x22 :: tail))
                    (by rw [ofNat_toNat (by omega)]; omega)
                    (by rw [ofNat_toNat (by omega)]; omega)] at hcs
                  exact absurd hcs (by simp)
              · intro cs rest h
                rw [bytesOf_body_one] at h
                rw [scanCharsFrom_control off (UInt8.ofNat hd)
                  (bytesOf (tl ++ 0x22 :: tail))
                  (by rw [ofNat_toNat (by omega)]; omega)
                  (by rw [ofNat_toNat (by omega)]; omega)] at h
                exact absurd h (by simp)
            · by_cases hlt80 : hd < 0x80
              · have hshape_tl : BodyShape tl := BodyShape_ordinary hshape hq hs
                have hbody_tl : ∀ j, j < tl.length → tl.getD j 0 < 0x80 := by
                  intro j hj
                  have := hbody (j + 1) (by simp only [List.length_cons]; omega)
                  simpa using this
                have hlt_tl : tl.length < n := by
                  simp only [List.length_cons] at hlen ⊢
                  omega
                have ih_tl := ih tl.length hlt_tl tl rfl tail (p + 1) (off + 1) hbody_tl
                  hshape_tl
                have hnc : IsNoncharacter hd = false := noncharacter_of_lt hlt80
                have hq' : UInt8.ofNat hd ≠ (0x22 : UInt8) := by
                  intro hh
                  apply hq
                  have := (ofNat_eq_toNat (b := hd) (x := (0x22 : UInt8))
                    (by omega)).mp hh
                  simpa using this
                have hs' : UInt8.ofNat hd ≠ (0x5C : UInt8) := by
                  intro hh
                  apply hs
                  have := (ofNat_eq_toNat (b := hd) (x := (0x5C : UInt8))
                    (by omega)).mp hh
                  simpa using this
                constructor
                · constructor
                  · intro hb
                    rw [bodyVerdictFrom_ascii hd tl p hlt20 hs] at hb
                    obtain ⟨cs, hcs⟩ := (ih_tl.1).mp hb
                    rw [bytesOf_body_one]
                    rw [scanCharsFrom_ascii off (UInt8.ofNat hd)
                      (bytesOf (tl ++ 0x22 :: tail)) hq' hs'
                      (ofNat_lt_80 hlt80)
                      (by rw [ofNat_toNat (by omega)]; omega)]
                    rw [ofNat_toNat (by omega)]
                    exact (okCons_ok_iff hnc).mpr ⟨cs, hcs⟩
                  · rintro ⟨cs, hcs⟩
                    rw [bytesOf_body_one] at hcs
                    rw [scanCharsFrom_ascii off (UInt8.ofNat hd)
                      (bytesOf (tl ++ 0x22 :: tail)) hq' hs'
                      (ofNat_lt_80 hlt80)
                      (by rw [ofNat_toNat (by omega)]; omega)] at hcs
                    rw [ofNat_toNat (by omega)] at hcs
                    obtain ⟨cs', hcs'⟩ := (okCons_ok_iff hnc).mp ⟨cs, hcs⟩
                    rw [bodyVerdictFrom_ascii hd tl p hlt20 hs]
                    exact (ih_tl.1).mpr ⟨cs', hcs'⟩
                · intro cs rest h
                  rw [bytesOf_body_one] at h
                  rw [scanCharsFrom_ascii off (UInt8.ofNat hd)
                    (bytesOf (tl ++ 0x22 :: tail)) hq' hs'
                    (ofNat_lt_80 hlt80)
                    (by rw [ofNat_toNat (by omega)]; omega)] at h
                  rw [ofNat_toNat (by omega)] at h
                  obtain ⟨cs', hcs'⟩ := (okCons_ok_iff hnc (fin := rest)).mp ⟨cs, h⟩
                  exact ih_tl.2 cs' rest hcs'
              · have h0 := hbody 0 (by simp only [List.length_cons]; omega)
                simp only [List.getD_cons_zero] at h0
                omega
/-! ## Span decomposition and the F3 theorems -/

/-- Lookup at a position inside a list is the `getElem` there. -/
theorem getD_eq_getElem {l : List Nat} {i : Nat} (h : i < l.length) :
    l.getD i 0 = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

/-- A delimiter preceded by the body is a quote. -/
private theorem spanFrom_quote_local (rest : List Nat) (base : Nat) :
    spanFrom (0x22 :: rest) base = some base := by
  cases rest with
  | nil => rw [spanFrom.eq_2]; simp
  | cons a rest1 => rw [spanFrom.eq_3]; simp

/-- The delimiter scan never returns a position before its base. -/
private theorem spanFrom_ge {l : List Nat} {a c : Nat} (h : spanFrom l a = some c) :
    a ≤ c := by
  have key : ∀ (m : Nat) (l : List Nat), l.length = m → ∀ (a c : Nat),
      spanFrom l a = some c → a ≤ c := by
    intro m
    induction m using Nat.strongRecOn with
    | _ m ih =>
      intro l hl a c h
      cases l with
      | nil => rw [spanFrom.eq_1] at h; cases h
      | cons b rest =>
        by_cases hq : b = 0x22
        · subst hq
          rw [spanFrom_quote_local rest a] at h
          cases h; omega
        · by_cases hs : b = 0x5C
          · subst hs
            cases rest with
            | nil =>
                rw [spanFrom.eq_2] at h
                simp at h
            | cons a1 rest1 =>
                rw [spanFrom.eq_3] at h
                simp at h
                have hlt : rest1.length < m := by
                  simp only [List.length_cons] at hl ⊢
                  omega
                have := ih rest1.length hlt rest1 rfl (a + 2) c h
                omega
          · cases rest with
            | nil =>
                rw [spanFrom.eq_2] at h
                simp [hq, hs] at h
                rw [spanFrom.eq_1] at h
                cases h
            | cons a1 rest1 =>
                rw [spanFrom.eq_3] at h
                simp [hq, hs] at h
                have hlt : (a1 :: rest1).length < m := by
                  simp only [List.length_cons] at hl ⊢
                  omega
                have := ih (a1 :: rest1).length hlt (a1 :: rest1) rfl (a + 1) c h
                omega
  exact key l.length l rfl a c h

/-- The body list has the span's width. -/
theorem bodyList_length {doc : List Nat} {n quote close : Nat}
    (hclose : close < n) (hlen : n ≤ doc.length) :
    (bodyList doc quote close).length = close - (quote + 1) := by
  unfold bodyList
  rw [List.length_take, List.length_drop, Nat.min_eq_left]
  omega

/-- The prefix from the opening quote splits at the body. -/
theorem docView_decomp {doc : List Nat} {n quote close : Nat}
    (hqclose : quote + 1 ≤ close) (hclose : close < n) (hlen : n ≤ doc.length)
    (hbyte : doc.getD close 0 = 0x22) :
    (doc.take n).drop (quote + 1) =
      bodyList doc quote close ++ 0x22 :: (doc.take n).drop (close + 1) := by
  unfold bodyList
  have h1 : List.drop (quote + 1) (doc.take n) =
      List.take (n - (quote + 1)) (List.drop (quote + 1) doc) := List.drop_take
  have h2 : List.drop (close + 1) (doc.take n) =
      List.take (n - (close + 1)) (List.drop (close + 1) doc) := List.drop_take
  rw [h1, h2]
  have hk : n - (quote + 1) = (close - (quote + 1)) + (n - close) := by omega
  rw [hk, List.take_add]
  have hdd : List.drop (close - (quote + 1)) (List.drop (quote + 1) doc) =
      List.drop close doc := by
    rw [List.drop_drop]
    congr 1
    omega
  rw [hdd]
  have hdoc : close < doc.length := by omega
  rw [List.drop_eq_getElem_cons hdoc]
  rw [show doc[close] = 0x22 from by
    rw [← getD_eq_getElem hdoc]
    exact hbyte]
  have hns : n - close = (n - (close + 1)) + 1 := by omega
  rw [hns, List.take_succ_cons]

/-- A body whose appended quote the delimiter scan returns at the body's end has
the complete-unit walk shape. -/
theorem bodyShape_of_span : ∀ (body tail : List Nat) (b : Nat),
    spanFrom (body ++ 0x22 :: tail) b = some (b + body.length) → BodyShape body := by
  have key : ∀ (m : Nat) (body : List Nat), body.length = m →
      ∀ (tail : List Nat) (b : Nat),
        spanFrom (body ++ 0x22 :: tail) b = some (b + body.length) → BodyShape body := by
    intro m
    induction m using Nat.strongRecOn with
    | _ m ih =>
      intro body hl tail b h
      cases body with
      | nil => trivial
      | cons hd tl =>
        by_cases hq : hd = 0x22
        · subst hq
          exfalso
          have h2 := h
          rw [List.cons_append, spanFrom_quote_local] at h2
          simp only [Option.some.injEq, List.length_cons] at h2
          omega
        · by_cases hs : hd = 0x5C
          · subst hs
            cases tl with
            | nil =>
                exfalso
                have h2 := h
                rw [List.cons_append, List.nil_append] at h2
                rw [spanFrom.eq_3] at h2
                simp at h2
                have := spanFrom_ge h2
                omega
            | cons e r1 =>
                unfold BodyShape
                simp only [if_neg hq, if_pos rfl]
                have h2 := h
                rw [List.cons_append, List.cons_append] at h2
                rw [spanFrom.eq_3] at h2
                simp at h2
                have hlt : r1.length < m := by
                  simp only [List.length_cons] at hl ⊢
                  omega
                have h2' : spanFrom (r1 ++ 0x22 :: tail) (b + 2) =
                    some ((b + 2) + r1.length) := by
                  have hs : b + (r1.length + 1 + 1) = (b + 2) + r1.length := by omega
                  simpa [hs] using h2
                exact ih r1.length hlt r1 rfl tail (b + 2) h2'
          · unfold BodyShape
            simp only [if_neg hq, if_neg hs]
            cases tl with
            | nil =>
                have h2 := h
                rw [List.cons_append, List.nil_append, spanFrom.eq_3] at h2
                simp [hq, hs] at h2
                trivial
            | cons a1 rest1 =>
                have h2 := h
                rw [List.cons_append, List.cons_append, spanFrom.eq_3] at h2
                simp [hq, hs] at h2
                have hlt : (a1 :: rest1).length < m := by
                  simp only [List.length_cons] at hl ⊢
                  omega
                have h2' : spanFrom ((a1 :: rest1) ++ 0x22 :: tail) (b + 1) =
                    some ((b + 1) + (a1 :: rest1).length) := by
                  have hs : b + (rest1.length + 1 + 1) = (b + 1) + (rest1.length + 1) := by
                    omega
                  simpa [hs, List.length_cons] using h2
                exact ih (a1 :: rest1).length hlt (a1 :: rest1) rfl tail (b + 1) h2'
  intro body tail b h
  exact key body.length body rfl tail b h

/-- The validator's acceptance is the scanner's acceptance on a span. -/
theorem bodyVerdict_scanCharsFrom_span {doc : List Nat} {n quote close : Nat}
    (h : SpanOk doc n quote close) :
    bodyVerdict doc quote close = none ↔
      ∃ cs : List Nat,
        scanCharsFrom 0 ((docView doc n).drop (quote + 1)) =
          .ok (cs, (docView doc n).drop (close + 1)) := by
  obtain ⟨hspanAt, hquote, hclosen, hlen, hlt256, hascii⟩ := h
  obtain ⟨hqclose, hclose_n, hbyte⟩ := spanAt_spec hspanAt
  have hdoclen : close < doc.length := by omega
  have hdecomp := docView_decomp (doc := doc) (n := n) (quote := quote) (close := close)
    (by omega) hclosen hlen hbyte
  have hL : (docView doc n).drop (quote + 1) =
      bytesOf (bodyList doc quote close ++ 0x22 :: (doc.take n).drop (close + 1)) := by
    rw [docView, bytesOf_drop, hdecomp]
  have hR : (docView doc n).drop (close + 1) =
      bytesOf ((doc.take n).drop (close + 1)) := by
    rw [docView, bytesOf_drop]
  have hbodyLen := bodyList_length (doc := doc) (n := n) (quote := quote) (close := close)
    hclosen hlen
  have hspanEq : spanFrom (bodyList doc quote close ++ 0x22 :: (doc.take n).drop (close + 1))
      (quote + 1) = some ((quote + 1) + (bodyList doc quote close).length) := by
    have hsa := hspanAt
    unfold spanAt at hsa
    have htake : (doc.drop (quote + 1)).take (n - (quote + 1)) =
        (doc.take n).drop (quote + 1) := by
      rw [List.drop_take]
    rw [htake, hdecomp] at hsa
    have hsum : (quote + 1) + (close - (quote + 1)) = close := by omega
    rw [hbodyLen, hsum]
    exact hsa
  have hbody : ∀ j, j < (bodyList doc quote close).length →
      (bodyList doc quote close).getD j 0 < 0x80 := by
    intro j hj
    rw [bodyList_getD (by omega)]
    exact hascii j (by omega)
  have hshape := bodyShape_of_span (bodyList doc quote close)
    ((doc.take n).drop (close + 1)) (quote + 1) hspanEq
  have hcore := bodyVerdict_scanChars_aux (bodyList doc quote close).length
    (bodyList doc quote close) rfl ((doc.take n).drop (close + 1)) (quote + 1) 0 hbody hshape
  show bodyVerdictFrom (bodyList doc quote close) (quote + 1) = none ↔
    ∃ cs, scanCharsFrom 0 ((docView doc n).drop (quote + 1)) =
      .ok (cs, (docView doc n).drop (close + 1))
  rw [hL, hR]
  exact hcore.1

/-- Any accepting scan on a span stops after the closing quote. -/
theorem bodyVerdict_scanCharsFrom_span_stop {doc : List Nat} {n quote close : Nat}
    (h : SpanOk doc n quote close) :
    ∀ (cs : List Nat) (rest : Bytes),
      scanCharsFrom 0 ((docView doc n).drop (quote + 1)) = .ok (cs, rest) →
        rest = (docView doc n).drop (close + 1) := by
  obtain ⟨hspanAt, hquote, hclosen, hlen, hlt256, hascii⟩ := h
  obtain ⟨hqclose, hclose_n, hbyte⟩ := spanAt_spec hspanAt
  have hdecomp := docView_decomp (doc := doc) (n := n) (quote := quote) (close := close)
    (by omega) hclosen hlen hbyte
  have hL : (docView doc n).drop (quote + 1) =
      bytesOf (bodyList doc quote close ++ 0x22 :: (doc.take n).drop (close + 1)) := by
    rw [docView, bytesOf_drop, hdecomp]
  have hR : (docView doc n).drop (close + 1) =
      bytesOf ((doc.take n).drop (close + 1)) := by
    rw [docView, bytesOf_drop]
  have hbodyLen := bodyList_length (doc := doc) (n := n) (quote := quote) (close := close)
    hclosen hlen
  have hspanEq : spanFrom (bodyList doc quote close ++ 0x22 :: (doc.take n).drop (close + 1))
      (quote + 1) = some ((quote + 1) + (bodyList doc quote close).length) := by
    have hsa := hspanAt
    unfold spanAt at hsa
    have htake : (doc.drop (quote + 1)).take (n - (quote + 1)) =
        (doc.take n).drop (quote + 1) := by
      rw [List.drop_take]
    rw [htake, hdecomp] at hsa
    have hsum : (quote + 1) + (close - (quote + 1)) = close := by omega
    rw [hbodyLen, hsum]
    exact hsa
  have hbody : ∀ j, j < (bodyList doc quote close).length →
      (bodyList doc quote close).getD j 0 < 0x80 := by
    intro j hj
    rw [bodyList_getD (by omega)]
    exact hascii j (by omega)
  have hshape := bodyShape_of_span (bodyList doc quote close)
    ((doc.take n).drop (close + 1)) (quote + 1) hspanEq
  have hcore := bodyVerdict_scanChars_aux (bodyList doc quote close).length
    (bodyList doc quote close) rfl ((doc.take n).drop (close + 1)) (quote + 1) 0 hbody hshape
  intro cs rest hcs
  rw [hR]
  rw [hL] at hcs
  exact hcore.2 cs rest hcs

/-- On a span, acceptance is `scanCharsEnd` accepting with the closing stop. -/
theorem bodyVerdict_accept_iff_scanCharsEnd
    {doc : List Nat} {n quote close : Nat} (h : SpanOk doc n quote close) :
    bodyVerdict doc quote close = none ↔
      ∃ cs stop,
        scanCharsEnd (docView doc n) (quote + 1) 0 = .ok (cs, stop) ∧
          stop.val = close + 1 := by
  have hS := h
  obtain ⟨hspanAt, hquote, hclosen, hlen, hlt256, hascii⟩ := h
  obtain ⟨hqclose, hclose_n, hbyte⟩ := spanAt_spec hspanAt
  have hcore := bodyVerdict_scanCharsFrom_span hS
  have hstop := bodyVerdict_scanCharsFrom_span_stop hS
  have hbs : (docView doc n).size = n := docView_size hlen
  constructor
  · intro hb
    obtain ⟨cs, hcs⟩ := hcore.mp hb
    obtain ⟨stop, hsc, hdrop⟩ := scanCharsEnd_ok_of_scanCharsFrom
      (bs := docView doc n) (i := quote + 1) (off := 0) (cs := cs) hcs
    exact ⟨cs, stop, hsc, drop_index_eq stop.property (by omega) hdrop⟩
  · rintro ⟨cs, stop, hsc, hstopv⟩
    apply hcore.mpr
    refine ⟨cs, ?_⟩
    obtain ⟨rest, hfrom, hdrop⟩ := scanCharsEnd_sound hsc
    rw [hstopv] at hdrop
    rw [hdrop]
    exact hfrom

/-- On a span, acceptance is exactly the strict-character relation. -/
theorem bodyVerdict_accept_iff_StrChars
    {doc : List Nat} {n quote close : Nat} (h : SpanOk doc n quote close) :
    bodyVerdict doc quote close = none ↔
      ∃ cs : List Nat,
        StrChars .strict ((docView doc n).drop (quote + 1)) cs
          ((docView doc n).drop (close + 1)) := by
  have hS := h
  obtain ⟨hspanAt, hquote, hclosen, hlen, hlt256, hascii⟩ := h
  obtain ⟨hqclose, hclose_n, hbyte⟩ := spanAt_spec hspanAt
  have hb := bodyVerdict_accept_iff_scanCharsEnd hS
  have hstop := bodyVerdict_scanCharsFrom_span_stop hS
  have hbs : (docView doc n).size = n := docView_size hlen
  constructor
  · intro haccept
    obtain ⟨cs, stop, hsc, hstopv⟩ := hb.mp haccept
    obtain ⟨rest, hfrom, hdrop⟩ := scanCharsEnd_sound hsc
    rw [hstopv] at hdrop
    have hchars : scanChars ((docView doc n).drop (quote + 1)) =
        .ok (cs, (docView doc n).drop (close + 1)) := by
      rw [scanChars_eq]
      rw [hdrop]
      exact hfrom
    exact ⟨cs, (scanChars_iff _ _ _).mp hchars⟩
  · rintro ⟨cs, hchars⟩
    have hsc : scanChars ((docView doc n).drop (quote + 1)) =
        .ok (cs, (docView doc n).drop (close + 1)) :=
      (scanChars_iff _ _ _).mpr hchars
    rw [scanChars_eq] at hsc
    obtain ⟨stop, hscEnd, hdrop⟩ := scanCharsEnd_ok_of_scanCharsFrom
      (bs := docView doc n) (i := quote + 1) (off := 0) (cs := cs) hsc
    apply hb.mpr
    refine ⟨cs, stop, hscEnd, ?_⟩
    exact drop_index_eq stop.property (by omega) hdrop

/-- On a span, refusal is exactly the scanner reporting an error. -/
theorem bodyVerdict_reject_iff_scanCharsEnd_error
    {doc : List Nat} {n quote close : Nat} (h : SpanOk doc n quote close) :
    bodyVerdict doc quote close ≠ none ↔
      ∃ e : ScanError, scanCharsEnd (docView doc n) (quote + 1) 0 = .error e := by
  have hS := h
  obtain ⟨hspanAt, hquote, hclosen, hlen, hlt256, hascii⟩ := h
  obtain ⟨hqclose, hclose_n, hbyte⟩ := spanAt_spec hspanAt
  have hb := bodyVerdict_accept_iff_scanCharsEnd hS
  have hstop := bodyVerdict_scanCharsFrom_span_stop hS
  have hbs : (docView doc n).size = n := docView_size hlen
  have hOkStop : ∀ (cs : List Nat) (stop : { m : Nat // m ≤ (docView doc n).size }),
      scanCharsEnd (docView doc n) (quote + 1) 0 = .ok (cs, stop) → stop.val = close + 1 := by
    intro cs stop hsc
    obtain ⟨rest, hfrom, hdrop⟩ := scanCharsEnd_sound hsc
    have hrest : rest = (docView doc n).drop (close + 1) := hstop cs rest hfrom
    rw [hrest] at hdrop
    exact drop_index_eq stop.property (by omega) hdrop
  constructor
  · intro hne
    cases hsc : scanCharsEnd (docView doc n) (quote + 1) 0 with
    | error e => exact ⟨e, rfl⟩
    | ok p =>
        obtain ⟨cs, stop⟩ := p
        exact absurd (hb.mpr ⟨cs, stop, hsc, hOkStop cs stop hsc⟩) hne
  · rintro ⟨e, he⟩ hbv
    obtain ⟨cs, stop, hsc, hstopv⟩ := hb.mp hbv
    rw [hsc] at he
    exact absurd he (by simp)

/-- Concrete rows check the model and the scanner at the same spans. -/
example : bodyVerdict [0x22, 0x61, 0x62, 0x63, 0x22] 0 4 = none := by decide
example : bodyVerdict [0x22, 0x61, 0x01, 0x62, 0x22] 0 4 =
    some (.controlCharacter, 2) := by decide
example : bodyVerdict [0x22, 0x61, 0x5C, 0x71, 0x22] 0 4 =
    some (.badEscape, 2) := by decide

/-- The scanner accepts and refuses at the same spans as the model rows. -/
example : (scanCharsEnd (docView [0x22, 0x61, 0x62, 0x63, 0x22] 5) 1 0).isOk = true := by
  decide
example : (scanCharsEnd (docView [0x22, 0x61, 0x01, 0x62, 0x22] 5) 1 0).isOk = false := by
  decide

#print axioms bodyVerdict_accept_iff_StrChars
#print axioms bodyVerdict_accept_iff_scanCharsEnd
#print axioms bodyVerdict_reject_iff_scanCharsEnd_error
end Zigolean.ParserProof.StringBody
