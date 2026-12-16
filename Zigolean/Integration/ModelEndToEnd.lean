/-
# C4/C5 model-level end-to-end theorems

These are the kernel-checked integration consequences of the already proved
E1-E4 codec laws, L1/L2 parser model and D1/D2/N1 encoder laws:

* `loads_dumps_value` and `loads_dumps_pyValue` compose a C5 `PyJson`
  construction (or a `Python.PyValue` tree) with the shipped `encodeShipped`
  bytes and the fused parser's `entry_vs_reference_holds`;
* `dumps_loads_of_decode` and `dumps_loads_of_entry` compose a successful
  compact encoder walk with `canonicalShipped`, the reference decoder and the
  parser verdict;
* `loads_refusal_limits_utf8` packages the parser verdict/refusal/depth-limit
  correspondence;
* `loads_utf8_noncharacter` exposes the `badUtf8` precedence and the
  noncharacter/unpaired-surrogate site classification;
* `dumps_refusal_side` exposes the proved cycle/depth/key refusal laws.

Nothing here claims the shipped Zig parser/encoder source executes these
models; that source-refinement boundary is named in `Zigolean.Integration.Walls`
and `Zigolean.Integration.EndToEnd`.
-/
import Zigolean.Integration.PyJsonConstruction
import Zigolean.Integration.Memory
import Zigolean.ParserProof.ModelFused.Laws
import Zigolean.ParserProof.ModelFused.Utf8Bridge
import Zigolean.Python.DumpsLaws

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zigolean.Integration

open LeanLLVM.JSON
open Zigolean.ParserProof.ModelFused

/-! ## Parser model refusal, depth limit and UTF-8 / noncharacter sites -/

/-- A document the reference decode accepts beyond the parser depth limit is
refused by the depth verdict. -/
theorem entry_depthExceeded_of_decode_deep {bs : Bytes} {v : Value}
    (hdec : Zigolean.JsonCodec.decode bs = some v)
    (hdeep : maxDepth < Value.depth v) :
    ∃ o : Nat, entry bs = .depthExceeded o := by
  have hvalid : ValidDocument bs v :=
    (decode_iff_validDocument_holds bs v).mp hdec
  cases hout : entry bs with
  | ok w =>
      have hw := (entry_vs_reference_holds bs w).mp hout
      have hwv : w = v := Option.some.inj (hw.1.symm.trans hdec)
      rw [hwv] at hw
      omega
  | invalid r =>
      have hbom : HasBOMB bs = false := by
        cases hb : HasBOMB bs with
        | false => rfl
        | true =>
            have hnot := not_validDocument_of_hasBOMB (bs := bs) (v := v) hb
            exact absurd hvalid hnot
      have hfused : fusedParse bs = .invalid r := by
        rw [← hout]
        exact (entry_eq_fused_holds bs hbom).symm
      have hst : StrictText bs v := (valid_iff_strict bs v).mp hvalid
      exact absurd ⟨v, hst⟩ (parse_invalid_no_text_holds bs r hfused)
  | depthExceeded o => exact ⟨o, rfl⟩
  | buildFailed w =>
      exact absurd hout (entry_range_holds.1 bs w)
  | noMemory => exact absurd hout (entry_range_holds.2.1 bs)
  | badTape => exact absurd hout (entry_range_holds.2.2 bs)

/-- A decoded valid value is either accepted by `entry` or refused at the
depth verdict. -/
theorem entry_ok_or_depth_of_decode {bs : Bytes} {v : Value}
    (hdec : Zigolean.JsonCodec.decode bs = some v) :
    entry bs = .ok v ∨ ∃ o : Nat, entry bs = .depthExceeded o := by
  by_cases hle : Value.depth v ≤ maxDepth
  · exact Or.inl ((entry_vs_reference_holds bs v).mpr ⟨hdec, hle⟩)
  · exact Or.inr (entry_depthExceeded_of_decode_deep hdec (by omega))

/-- Classification of an `entry` refusal other than the leading byte-order-mark
refusal, inherited from the fused parser's full classification. -/
theorem entry_invalid_classification {bs : Bytes} {r : Refusal}
    (h : entry bs = .invalid r) (hnotbom : r.reason ≠ .byteOrderMark) :
    (r.reason = .badUtf8 ↔ ¬ Utf8Chars bs) ∧
    (r.reason = .badUtf8 → r.offset = bs.length) ∧
    (r.reason = .noncharacter → NoncharSite bs r.offset) ∧
    (r.reason = .unpairedSurrogate → SurrogateSite bs r.offset) ∧
    (r.reason ≠ .badUtf8 → strictUtf8 bs = true ∧ r.offset ≤ bs.length) := by
  have hbom : HasBOMB bs = false := by
    cases hb : HasBOMB bs with
    | false => rfl
    | true =>
        have he := entry_bom_holds bs hb
        rw [he] at h
        injection h with hRef
        have hEq : r = ⟨.byteOrderMark, 0⟩ := hRef.symm
        exact absurd (by rw [hEq]) hnotbom
  have hfused : fusedParse bs = .invalid r := by
    rw [← h]
    exact (entry_eq_fused_holds bs hbom).symm
  have hcls := refusal_classification_holds.1 bs r hfused
  rcases hcls with
    ⟨h1, h2, _h3, _h4, h5, _h6, _h7, _h8, _h9, _h10, _h11, h12, h13, _h14⟩
  exact ⟨h1, h2, h12, h13, h5⟩

/-- An `entry` refusal offset lies inside the document (the byte-order-mark
refusal contributes offset zero). -/
theorem entry_invalid_offset_le_length {bs : Bytes} {r : Refusal}
    (h : entry bs = .invalid r) : r.offset ≤ bs.length := by
  by_cases hbom : HasBOMB bs = true
  · have he := entry_bom_holds bs hbom
    rw [he] at h
    injection h with hRef
    have hEq : r = ⟨.byteOrderMark, 0⟩ := hRef.symm
    rw [hEq]
    exact Nat.zero_le _
  · have hbf : HasBOMB bs = false := by
      cases hb : HasBOMB bs with
      | false => rfl
      | true => exact absurd hb hbom
    have hfused : fusedParse bs = .invalid r := by
      rw [← h]
      exact (entry_eq_fused_holds bs hbf).symm
    have hcls := refusal_classification_holds.1 bs r hfused
    rcases hcls with
      ⟨_h1, h2, _h3, _h4, h5, _h6, _h7, _h8, _h9, _h10, _h11, _h12,
        _h13, _h14⟩
    by_cases hb : r.reason = .badUtf8
    · rw [h2 hb]
      exact Nat.le_refl _
    · exact (h5 hb).2

/-- A depth verdict is an in-document opening bracket and only occurs on
UTF-8 text. -/
theorem entry_depthExceeded_site {bs : Bytes} {o : Nat}
    (h : entry bs = .depthExceeded o) :
    o < bs.length ∧ (bs[o]? = some 0x5B ∨ bs[o]? = some 0x7B) ∧
      Utf8Chars bs := by
  have hbom : HasBOMB bs = false := by
    cases hb : HasBOMB bs with
    | false => rfl
    | true =>
        have he := entry_bom_holds bs hb
        rw [he] at h
        cases h
  have hfused : fusedParse bs = .depthExceeded o := by
    rw [← h]
    exact (entry_eq_fused_holds bs hbom).symm
  have hsite := parse_depth_offset_site_holds bs o hfused
  have hutf := parse_utf8_precedence_holds.2.2 bs o hfused
  exact ⟨hsite.1, hsite.2, hutf⟩

/-- The unified parser refusal, depth-limit and acceptance correspondence. -/
theorem loads_refusal_limits_utf8 :
    (∀ (bs : Bytes) (v : Value),
      entry bs = .ok v ↔
        Zigolean.JsonCodec.decode bs = some v ∧ Value.depth v ≤ maxDepth) ∧
    (∀ (bs : Bytes) (v : Value), Zigolean.JsonCodec.decode bs = some v →
      Value.depth v ≤ maxDepth → entry bs = .ok v) ∧
    (∀ (bs : Bytes) (v : Value), Zigolean.JsonCodec.decode bs = some v →
      maxDepth < Value.depth v → ∃ o : Nat, entry bs = .depthExceeded o) ∧
    (∀ (bs : Bytes) (v : Value), Zigolean.JsonCodec.decode bs = some v →
      entry bs = .ok v ∨ ∃ o : Nat, entry bs = .depthExceeded o) ∧
    (∀ (bs : Bytes) (r : Refusal), entry bs = .invalid r →
      r.offset ≤ bs.length) ∧
    (∀ (bs : Bytes) (o : Nat), entry bs = .depthExceeded o →
      o < bs.length ∧ (bs[o]? = some 0x5B ∨ bs[o]? = some 0x7B) ∧
        Utf8Chars bs) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro bs v
    exact entry_vs_reference_holds bs v
  · intro bs v hdec hdepth
    exact (entry_vs_reference_holds bs v).mpr ⟨hdec, hdepth⟩
  · intro bs v hdec hdeep
    exact entry_depthExceeded_of_decode_deep hdec hdeep
  · intro bs v hdec
    exact entry_ok_or_depth_of_decode hdec
  · intro bs r h
    exact entry_invalid_offset_le_length h
  · intro bs o h
    exact entry_depthExceeded_site h

/-- UTF-8 precedence, noncharacter/unpaired-surrogate refusal sites and the
UTF-8 property of every shipped-policy encoding. -/
theorem loads_utf8_noncharacter :
    (∀ (bs : Bytes) (r : Refusal), entry bs = .invalid r →
      r.reason ≠ .byteOrderMark →
        (r.reason = .badUtf8 ↔ ¬ Utf8Chars bs) ∧
        (r.reason = .badUtf8 → r.offset = bs.length) ∧
        (r.reason = .noncharacter → NoncharSite bs r.offset) ∧
        (r.reason = .unpairedSurrogate → SurrogateSite bs r.offset) ∧
        (r.reason ≠ .badUtf8 → strictUtf8 bs = true ∧ r.offset ≤ bs.length)) ∧
    (∀ (v : Value), Zigolean.JsonCodec.Encodable v →
      Utf8Chars (Zigolean.Python.Dumps.encodeShipped v)) := by
  constructor
  · intro bs r h hnotbom
    exact entry_invalid_classification h hnotbom
  · intro v h
    exact (strictUtf8Iff _).mp
      (strictUtf8_of_strictText
        (Zigolean.Python.DumpsLaws.S12.strictText_encodeShipped v h))

/-! ## C4/C5 loads-after-dumps theorems -/

/-- C4/C5 model `loads_dumps` over a constructed `PyJson` graph: when the
graph denotes `v` under the C5 relation and `v` fits the parser depth limit,
the shipped-policy bytes of `v` are accepted by the fused parser as `v`. -/
theorem loads_dumps_value {ft : Zigolean.CPython.FloatText}
    {x : Zigolean.CPython.PyJson} {v : Value}
    (h : PyJsonConstruction ft x v)
    (hdepth : Value.depth v ≤ maxDepth) :
    entry (Zigolean.Python.Dumps.encodeShipped v) = .ok v :=
  h.parses_back hdepth

/-- The same `loads_dumps` consequence through a `Python.PyValue` construction
matched to a C5 graph. -/
theorem loads_dumps_pyValue {ft : Zigolean.CPython.FloatText}
    {x : Zigolean.CPython.PyJson} {pv : Zigolean.Python.PyValue}
    (h : PyValueConstruction ft x pv)
    (hdepth : Value.depth (pyValueValue ft pv) ≤ maxDepth) :
    entry (Zigolean.Python.Dumps.encodeShipped (pyValueValue ft pv)) =
      .ok (pyValueValue ft pv) :=
  h.pyJsonConstruction.parses_back hdepth

/-- A round-trippable `Python.PyValue` tree's lifted denotation is accepted
when it fits the parser depth limit, without requiring a separate graph. -/
theorem loads_dumps_roundTrips_pyValue (ft : Zigolean.CPython.FloatText)
    (pv : Zigolean.Python.PyValue)
    (hr : Zigolean.Python.Dumps.RoundTrips pv)
    (hdepth : Value.depth (pyValueValue ft pv) ≤ maxDepth) :
    entry (Zigolean.Python.Dumps.encodeShipped (pyValueValue ft pv)) =
      .ok (pyValueValue ft pv) :=
  pyValue_roundTrips_parses_back ft pv hr hdepth

/-! ## C5 dumps-after-loads and canonicalisation -/

/-- The compact dumps output for a round-trippable tree is its shipped-policy
canonical document and decodes to its lifted denotation. -/
theorem dumps_loads_roundtrip
    (ft : Zigolean.CPython.FloatText) (pv : Zigolean.Python.PyValue)
    (hr : Zigolean.Python.Dumps.RoundTrips pv) (bs b : Bytes)
    (hok : Zigolean.Python.Dumps.encodePyValue (floatRenderersOfText ft)
        Zigolean.Python.Dumps.Options.compact pv = .ok bs)
    (hload : Zigolean.JsonCodec.decode b = some (pyValueValue ft pv)) :
    bs = Zigolean.Python.Dumps.canonicalShipped b ∧
      Zigolean.JsonCodec.decode bs = some (pyValueValue ft pv) := by
  have hbs : bs = Zigolean.Python.Dumps.encodeShipped (pyValueValue ft pv) :=
    pyValue_encodePyValue_eq_encodeShipped ft pv bs hok
  have hdec : Zigolean.JsonCodec.decode bs = some (pyValueValue ft pv) := by
    rw [hbs]
    exact pyValue_decode_encodeShipped ft pv hr
  constructor
  · unfold Zigolean.Python.Dumps.canonicalShipped
    rw [hload]
    dsimp only
    exact hbs
  · exact hdec

/-- The `dumps_loads` canonical consequence from a parser acceptance verdict. -/
theorem dumps_loads_of_entry
    (ft : Zigolean.CPython.FloatText) (pv : Zigolean.Python.PyValue)
    (hr : Zigolean.Python.Dumps.RoundTrips pv) (bs b : Bytes)
    (hok : Zigolean.Python.Dumps.encodePyValue (floatRenderersOfText ft)
        Zigolean.Python.Dumps.Options.compact pv = .ok bs)
    (hentry : entry b = .ok (pyValueValue ft pv)) :
    bs = Zigolean.Python.Dumps.canonicalShipped b ∧
      Zigolean.JsonCodec.decode bs = some (pyValueValue ft pv) := by
  have hdec : Zigolean.JsonCodec.decode b = some (pyValueValue ft pv) :=
    ((entry_vs_reference_holds b (pyValueValue ft pv)).mp hentry).1
  exact dumps_loads_roundtrip ft pv hr bs b hok hdec

/-- `canonicalShipped` is idempotent on every decodable document. -/
theorem canonicalShipped_stable_of_decode {b : Bytes} {v : Value}
    (hdec : Zigolean.JsonCodec.decode b = some v) :
    Zigolean.Python.Dumps.canonicalShipped
        (Zigolean.Python.Dumps.canonicalShipped b) =
      Zigolean.Python.Dumps.canonicalShipped b :=
  Zigolean.Python.DumpsLaws.canonicalShipped_stable b ⟨v, hdec⟩

/-- The proved encoder refusal-side laws (cycle, depth chain and non-string
key) are available alongside the successful round-trip above. -/
theorem dumps_refusal_side :
    (∀ (r : Zigolean.Python.Dumps.FloatRenderers)
        (o : Zigolean.Python.Dumps.Options) (h : Zigolean.Python.Dumps.Heap)
        (root : Nat), h.WellFormed → Zigolean.Python.Dumps.Heap.Cyclic h root →
        ¬ ∃ bs, Zigolean.Python.Dumps.encodeGraph r o h root = .ok bs) ∧
    (∀ (r : Zigolean.Python.Dumps.FloatRenderers)
        (o : Zigolean.Python.Dumps.Options) (h : Zigolean.Python.Dumps.Heap)
        (root leaf : Nat), h.WellFormed →
        Zigolean.Python.Dumps.Heap.ListChain h 1025 root leaf →
        ¬ Zigolean.Python.Dumps.Heap.Cyclic h root →
        Zigolean.Python.Dumps.encodeGraph r o h root = .error .depthExceeded) ∧
    (∀ (r : Zigolean.Python.Dumps.FloatRenderers)
        (o : Zigolean.Python.Dumps.Options) (h : Zigolean.Python.Dumps.Heap)
        (ref : Nat) (t : String), h.get? ref = some (.other t) →
        o.nonStrKeys = false →
        Zigolean.Python.Dumps.keyBody r o h ref =
          .error (.nonStringKey t)) :=
  ⟨Zigolean.Python.DumpsLaws.dumps_no_success_on_cycle,
   Zigolean.Python.DumpsLaws.dumps_depth_refusal,
   Zigolean.Python.DumpsLaws.dumps_key_refusal⟩

end Zigolean.Integration
