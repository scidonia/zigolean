/-
# The L1 contract statements

Every law the fused model owes, as a `Prop`-valued definition.  The statement
gate closes no proof obligation here: L2 proves `theorem <name>_holds : <name>`,
and the definitions keep the names and types stable for that step and for
downstream imports.

The reference is `Zigolean.JsonCodec.decode`: `decode_iff_validDocument` pins it
to `ValidDocument`, and the fused accept-side laws add exactly the depth bound.
-/
import Zigolean.ParserProof.ModelFused.Entry
import Zigolean.JsonCodec.Decode

set_option autoImplicit false

namespace Zigolean.ParserProof.ModelFused

open LeanLLVM.JSON
open ByteString

/-! ## L1-15 — UTF-8 and scan bridges -/

/-- The `i + k ≤ bs.length` conjunct is load-bearing: `Utf8Char` constrains the
suffix at `k`, not `k` itself, so a width past the document would otherwise
satisfy the converse vacuously when the character ends the input. -/
def utf8Step_spec : Prop :=
  ∀ (bs : Bytes) (i stop c k : Nat),
    (utf8Step bs i stop = some (c, k) ↔
      i + k ≤ stop ∧ k ≠ 0 ∧
      Utf8Char (bs.drop i) c ((bs.drop i).drop k) ∧
      i + k ≤ bs.length)

def strictUtf8_iff : Prop :=
  ∀ (bs : Bytes), strictUtf8 bs = true ↔ Utf8Chars bs

/-- The body scan is the byte reading.  The `to ≤ bs.length` premise is
load-bearing: past the document the function returns `none` while the clipped
slice is empty, so the unfixed form is false. -/
def decodeBody_spec : Prop :=
  ∀ (bs : Bytes) (lo to : Nat) (cs : List Nat), to ≤ bs.length →
    (decodeBody bs lo to = some cs ↔
      Utf8Reads ((bs.drop lo).take (to - lo)) cs)

def bodyNonchar_spec : Prop :=
  ∀ (bs : Bytes) (lo to : Nat) (cs : List Nat) (k : Nat),
    decodeBody bs lo to = some cs →
      ((bodyNonchar bs lo to = none ↔ ∀ c ∈ cs, IsNoncharacter c = false) ∧
       (bodyNonchar bs lo to = some k → lo ≤ k ∧ k < to))

/-! ## L1-16 — escaped-string contract -/

/-- The escaped-string decoder is the strict string body.  The `findClose` and
`bodyStart = q + 1` premises are load-bearing: without them the decoder reads a
raw quote inside the given range, and the body may start anywhere. -/
def decodeEscaped_spec : Prop :=
  ∀ (bs : Bytes) (q bodyStart close : Nat) (cs : List Nat),
    bodyStart = q + 1 →
    findClose bs q = some close →
    (decodeEscaped bs q bodyStart close = .done cs ↔
      bodyStart ≤ close ∧ close < bs.length ∧
      (∀ rest : Bytes,
        StrChars .strict
          ((bs.drop bodyStart).take (close - bodyStart) ++ (0x22 +: rest)) cs rest))

/-! ## L1-17 — soundness -/

def parse_sound : Prop :=
  ∀ (bs : Bytes) (v : Value), fusedParse bs = .ok v →
    ValidDocument bs v ∧ Value.depth v ≤ maxDepth

/-! ## L1-18 — completeness -/

def parse_complete : Prop :=
  ∀ (bs : Bytes) (v : Value),
    StrictText bs v → Value.depth v ≤ maxDepth → fusedParse bs = .ok v

/-! ## L1-19 — refusal soundness -/

def parse_invalid_no_text : Prop :=
  ∀ (bs : Bytes) (r : Refusal), fusedParse bs = .invalid r →
    ¬ ∃ v : Value, StrictText bs v

def parse_depth_sound : Prop :=
  ∀ (bs : Bytes) (o : Nat), fusedParse bs = .depthExceeded o →
    ∀ v : Value, StrictText bs v → maxDepth < Value.depth v

/-! ## L1-20 — offsets -/

def parse_refusal_offset_bound : Prop :=
  ∀ (bs : Bytes) (r : Refusal), fusedParse bs = .invalid r → r.offset ≤ bs.length

def parse_depth_offset_site : Prop :=
  ∀ (bs : Bytes) (o : Nat), fusedParse bs = .depthExceeded o →
    o < bs.length ∧ (bs[o]? = some 0x5B ∨ bs[o]? = some 0x7B)

def parse_unexpected_end_site : Prop :=
  ∀ (bs : Bytes) (r : Refusal), fusedParse bs = .invalid r →
    r.reason = .unexpectedEnd → bs[r.offset]? = some 0x22

/-! ## L1-21 — UTF-8 precedence -/

def parse_utf8_precedence : Prop :=
  (∀ (bs : Bytes) (r : Refusal), fusedParse bs = .invalid r →
      r.reason ≠ .badUtf8 → Utf8Chars bs) ∧
  (∀ (bs : Bytes) (r : Refusal), fusedParse bs = .invalid r →
      r.reason = .badUtf8 → r.offset = bs.length) ∧
  (∀ (bs : Bytes) (o : Nat), fusedParse bs = .depthExceeded o → Utf8Chars bs)

/-! ## L1-22 — fast-path soundness -/

def exactForm_sound : Prop :=
  ∀ (bs : Bytes) (v : Value), exactForm bs = some v → fusedParse bs = .ok v

def tiny_sound : Prop :=
  ∀ (bs : Bytes) (v : Value), tinyAccept bs = some v → fusedParse bs = .ok v

/-! ## L1-23 — entry laws -/

def entry_bom : Prop :=
  ∀ (bs : Bytes), HasBOMB bs = true → entry bs = .invalid ⟨.byteOrderMark, 0⟩

def entry_eq_fused : Prop :=
  ∀ (bs : Bytes), HasBOMB bs = false → entry bs = fusedParse bs

def entry_range : Prop :=
  (∀ (bs : Bytes) (v : Value), entry bs ≠ .buildFailed v) ∧
  (∀ (bs : Bytes), entry bs ≠ .noMemory) ∧
  (∀ (bs : Bytes), entry bs ≠ .badTape)

/-! ## L1-24 — budget adequacy and range -/

def fuel_adequate : Prop :=
  ∀ (bs : Bytes), fusedParse bs ≠ .badTape

def fused_range : Prop :=
  (∀ (bs : Bytes) (v : Value), fusedParse bs ≠ .buildFailed v) ∧
  (∀ (bs : Bytes), fusedParse bs ≠ .noMemory)

/-! ## L1-25 — depth boundary -/

def depth_boundary : Prop :=
  (∀ d : Nat, d + 1 ≤ maxDepth → fusedParse (nestedDoc d) = .ok (nestedArray d)) ∧
  (∀ d : Nat, maxDepth < d + 1 → fusedParse (nestedDoc d) = .depthExceeded maxDepth)

/-! ## L1-26 — the reference link -/

def decode_iff_validDocument : Prop :=
  ∀ (bs : Bytes) (v : Value),
    Zigolean.JsonCodec.decode bs = some v ↔ ValidDocument bs v

def fused_vs_reference : Prop :=
  ∀ (bs : Bytes) (v : Value),
    fusedParse bs = .ok v ↔
      (Zigolean.JsonCodec.decode bs = some v ∧ Value.depth v ≤ maxDepth)

def entry_vs_reference : Prop :=
  ∀ (bs : Bytes) (v : Value),
    entry bs = .ok v ↔
      (Zigolean.JsonCodec.decode bs = some v ∧ Value.depth v ≤ maxDepth)

def entry_not_ok_iff : Prop :=
  ∀ (bs : Bytes),
    (∀ v : Value, entry bs ≠ .ok v) ↔
      (Zigolean.JsonCodec.decode bs = none ∨
        ∃ v : Value, Zigolean.JsonCodec.decode bs = some v ∧ maxDepth < Value.depth v)

def deep_text_depth : Prop :=
  ∀ (bs : Bytes) (v : Value),
    Zigolean.JsonCodec.decode bs = some v → maxDepth < Value.depth v →
      ∃ o : Nat, fusedParse bs = .depthExceeded o

/-- The depth bound the reference's own limit gives a valid document: it is the
`maxDepth := bs.length` instantiation `decode` fixes. -/
def validDocument_depth_le : Prop :=
  ∀ (bs : Bytes) (v : Value), ValidDocument bs v → Value.depth v ≤ bs.length

/-- The token bound the reference's own limit gives a valid document. -/
def validDocument_tokenCount_le : Prop :=
  ∀ (bs : Bytes) (v : Value), ValidDocument bs v → Value.tokenCount v ≤ bs.length

/-- The observable-pair classification of the fused parser's refusal: the
whole-document UTF-8 check is the only source of `badUtf8` and overrides every
parse refusal; an `unexpectedEnd` is reported at a quote and trailing data
before the document's end, while every other reason carries an in-document
offset; a depth verdict is an opening bracket inside the document.  The
relational per-reason sites are not functions of `(bs, r)` and are not stated
here. -/
def refusal_classification : Prop :=
  (∀ (bs : Bytes) (r : Refusal), fusedParse bs = .invalid r →
      (r.reason = .badUtf8 ↔ ¬ Utf8Chars bs) ∧
      (r.reason = .badUtf8 → r.offset = bs.length) ∧
      (r.reason = .unexpectedEnd → bs[r.offset]? = some 0x22) ∧
      (r.reason = .trailingData → r.offset < bs.length) ∧
      (r.reason ≠ .badUtf8 → strictUtf8 bs = true ∧ r.offset ≤ bs.length)) ∧
  (∀ (bs : Bytes) (o : Nat), fusedParse bs = .depthExceeded o →
      o < bs.length ∧ (bs[o]? = some 0x5B ∨ bs[o]? = some 0x7B)) ∧
  (∀ (bs : Bytes) (o : Nat), ¬ Utf8Chars bs → fusedParse bs ≠ .depthExceeded o)

end Zigolean.ParserProof.ModelFused
