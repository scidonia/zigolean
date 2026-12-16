/-
# C4/C5 PyJson construction relation

`Zigolean.CPython.PyJson` states the object-graph-to-`Json.Value` relation
(`Denote`) and its codec consequences (`Encodable`, `Decodable`).  The Python
materializer model in `Zigolean.Python.Dumps` abstracts its object tree as
`Python.PyValue` and denotes it as `Dumps.toJson`.  This module joins those two
relations through the same `JsonCodec.Value` carrier:

* `floatRenderersOfText` lifts a `CPython.FloatText` interface to the
  `Dumps.FloatRenderers` record, so the float renderer of both denotations is
  the same function;
* `pyValueValue` is the resulting `PyValue → Value` denotation;
* `PyJsonConstruction` records a graph `x` whose `Denote` matches a
  `pyValueValue` carrier, and `PyValueConstruction` records the same for a
  `Python.PyValue` directly;
* the theorems below expose the proved encoder round-trip and UTF-8 facts
  already available from C5 and D2/N1.

No C4 source-construction theorem for the shipped Zig builder is claimed here:
the builder's CPython calls and the parser source walls remain the explicit
boundaries in `Zigolean.Integration.Walls` and the builder path contracts in
`Zigolean.Python.BuilderPath`.
-/
import Zigolean.CPython.PyJson
import Zigolean.Python.Dumps
import Zigolean.Python.DumpsLaws
import Zigolean.ParserProof.ModelFused.Laws
import Zigolean.ParserProof.ModelFused.Utf8Bridge

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zigolean.Integration

open LeanLLVM.JSON

/-- Lift the CPython float-text interface to the pure encoder's renderer
record.  Only `valueText` is consulted by `Dumps.toJson`; `scientific`,
`valueText` and `keyText` all use `ft.render`, while `shortForm` deliberately
returns `none`.  No short-form or policy claim is made here (those policies
live in `EncoderFloatSource` and `DumpsLaws`). -/
def floatRenderersOfText (ft : Zigolean.CPython.FloatText) :
    Zigolean.Python.Dumps.FloatRenderers :=
  { scientific := ft.render
    shortForm := fun _ => none
    valueText := ft.render
    keyText := ft.render }

/-- The `JsonCodec.Value` denoted by a `Python.PyValue` under a CPython
float-text interface: exactly `Dumps.toJson` with the lifted renderer. -/
def pyValueValue (ft : Zigolean.CPython.FloatText)
    (v : Zigolean.Python.PyValue) : Value :=
  Zigolean.Python.Dumps.toJson (floatRenderersOfText ft) v

/-- A `PyJson` graph that satisfies the C5 supported graph invariant and
denotes a value.  This is the construction record C4's builder must establish;
the fields are the existing C5 relation, not a new axiom. -/
structure PyJsonConstruction (ft : Zigolean.CPython.FloatText)
    (x : Zigolean.CPython.PyJson) (v : Value) : Prop where
  graphOk : x.GraphOk
  denotes : Zigolean.CPython.Denote ft x.heap x.root v
  valueEncodable : Zigolean.JsonCodec.Encodable v
  codecRoundTrip : Zigolean.JsonCodec.decode (Zigolean.JsonCodec.encode v) = some v

/-- Construct the C5 relation from the existing `CPython.Encodable` bundle. -/
theorem pyJsonConstruction_of_encodable {ft : Zigolean.CPython.FloatText}
    {x : Zigolean.CPython.PyJson} {v : Value}
    (h : Zigolean.CPython.Encodable ft x v) : PyJsonConstruction ft x v :=
  { graphOk := h.graphOk
    denotes := h.denotes
    valueEncodable := h.encodable
    codecRoundTrip := Zigolean.CPython.Encodable.decode_encode h }

theorem PyJsonConstruction.encodable {ft : Zigolean.CPython.FloatText}
    {x : Zigolean.CPython.PyJson} {v : Value}
    (h : PyJsonConstruction ft x v) : Zigolean.CPython.Encodable ft x v :=
  { graphOk := h.graphOk, denotes := h.denotes }

/-- The shipped-policy document for a constructed graph's value decodes back
to that value. -/
theorem PyJsonConstruction.decode_encodeShipped
    {ft : Zigolean.CPython.FloatText} {x : Zigolean.CPython.PyJson}
    {v : Value} (h : PyJsonConstruction ft x v) :
    Zigolean.JsonCodec.decode
        (Zigolean.Python.Dumps.encodeShipped v) = some v :=
  Zigolean.Python.DumpsLaws.S12.decode_encodeShipped v h.valueEncodable

/-- The parser model accepts the shipped-policy document of a constructed
graph's value when its nesting depth fits the fused parser's limit. -/
theorem PyJsonConstruction.parses_back
    {ft : Zigolean.CPython.FloatText} {x : Zigolean.CPython.PyJson}
    {v : Value} (h : PyJsonConstruction ft x v)
    (hdepth : Value.depth v ≤ Zigolean.ParserProof.ModelFused.maxDepth) :
    Zigolean.ParserProof.ModelFused.entry
        (Zigolean.Python.Dumps.encodeShipped v) = .ok v :=
  (Zigolean.ParserProof.ModelFused.entry_vs_reference_holds
      (Zigolean.Python.Dumps.encodeShipped v) v).mpr
    ⟨h.decode_encodeShipped, hdepth⟩

/-- The transported value of a constructed graph is UTF-8 text. -/
theorem PyJsonConstruction.utf8
    {ft : Zigolean.CPython.FloatText} {x : Zigolean.CPython.PyJson}
    {v : Value} (h : PyJsonConstruction ft x v) :
    Utf8Chars (Zigolean.Python.Dumps.encodeShipped v) :=
  (Zigolean.ParserProof.ModelFused.strictUtf8Iff _).mp
    (Zigolean.ParserProof.ModelFused.strictUtf8_of_strictText
      (Zigolean.Python.DumpsLaws.S12.strictText_encodeShipped v h.valueEncodable))

/-- A `Python.PyValue` tree matched by a C5 graph: the graph's `Denote`
equals the tree's lifted `toJson` denotation. -/
structure PyValueConstruction (ft : Zigolean.CPython.FloatText)
    (x : Zigolean.CPython.PyJson) (pv : Zigolean.Python.PyValue) : Prop where
  graphOk : x.GraphOk
  denotes : Zigolean.CPython.Denote ft x.heap x.root (pyValueValue ft pv)

theorem pyValueConstruction_of_encodable {ft : Zigolean.CPython.FloatText}
    {x : Zigolean.CPython.PyJson} {pv : Zigolean.Python.PyValue}
    (h : Zigolean.CPython.Encodable ft x (pyValueValue ft pv)) :
    PyValueConstruction ft x pv :=
  { graphOk := h.graphOk, denotes := h.denotes }

theorem pyValueConstruction_of_pyJsonConstruction
    {ft : Zigolean.CPython.FloatText} {x : Zigolean.CPython.PyJson}
    {pv : Zigolean.Python.PyValue}
    (h : PyJsonConstruction ft x (pyValueValue ft pv)) :
    PyValueConstruction ft x pv :=
  { graphOk := h.graphOk, denotes := h.denotes }

theorem PyValueConstruction.pyJsonConstruction
    {ft : Zigolean.CPython.FloatText} {x : Zigolean.CPython.PyJson}
    {pv : Zigolean.Python.PyValue} (h : PyValueConstruction ft x pv) :
    PyJsonConstruction ft x (pyValueValue ft pv) :=
  pyJsonConstruction_of_encodable
    { graphOk := h.graphOk, denotes := h.denotes }

theorem PyValueConstruction.valueEncodable
    {ft : Zigolean.CPython.FloatText} {x : Zigolean.CPython.PyJson}
    {pv : Zigolean.Python.PyValue} (h : PyValueConstruction ft x pv) :
    Zigolean.JsonCodec.Encodable (pyValueValue ft pv) :=
  Zigolean.CPython.Denote.encodable h.graphOk h.denotes

/-- The pure encoder denotation of a round-trippable tree is encodable. -/
theorem pyValue_encodable_of_roundTrips (ft : Zigolean.CPython.FloatText)
    (pv : Zigolean.Python.PyValue)
    (hr : Zigolean.Python.Dumps.RoundTrips pv) :
    Zigolean.JsonCodec.Encodable (pyValueValue ft pv) :=
  Zigolean.Python.DumpsLaws.toJson_encodable (floatRenderersOfText ft) pv hr
    (fun f hf => by
      simpa [floatRenderersOfText] using ft.rfc f hf)

theorem pyValue_decode_encodeShipped (ft : Zigolean.CPython.FloatText)
    (pv : Zigolean.Python.PyValue)
    (hr : Zigolean.Python.Dumps.RoundTrips pv) :
    Zigolean.JsonCodec.decode
        (Zigolean.Python.Dumps.encodeShipped (pyValueValue ft pv)) =
      some (pyValueValue ft pv) :=
  Zigolean.Python.DumpsLaws.S12.decode_encodeShipped (pyValueValue ft pv)
    (pyValue_encodable_of_roundTrips ft pv hr)

theorem pyValue_roundTrips_parses_back (ft : Zigolean.CPython.FloatText)
    (pv : Zigolean.Python.PyValue)
    (hr : Zigolean.Python.Dumps.RoundTrips pv)
    (hdepth : Value.depth (pyValueValue ft pv) ≤
      Zigolean.ParserProof.ModelFused.maxDepth) :
    Zigolean.ParserProof.ModelFused.entry
        (Zigolean.Python.Dumps.encodeShipped (pyValueValue ft pv)) =
      .ok (pyValueValue ft pv) :=
  (Zigolean.ParserProof.ModelFused.entry_vs_reference_holds
      (Zigolean.Python.Dumps.encodeShipped (pyValueValue ft pv))
      (pyValueValue ft pv)).mpr
    ⟨pyValue_decode_encodeShipped ft pv hr, hdepth⟩

/-- The compact encoder's bytes for a round-trippable tree are the
`encodeShipped` bytes of its lifted denotation. -/
theorem pyValue_encodePyValue_eq_encodeShipped
    (ft : Zigolean.CPython.FloatText) (pv : Zigolean.Python.PyValue)
    (bs : Bytes)
    (hok : Zigolean.Python.Dumps.encodePyValue
        (floatRenderersOfText ft) Zigolean.Python.Dumps.Options.compact pv =
      .ok bs) :
    bs = Zigolean.Python.Dumps.encodeShipped (pyValueValue ft pv) :=
  Zigolean.Python.DumpsLaws.encodePyValue_eq_encodeShipped
    (floatRenderersOfText ft) pv bs hok

/-- A successful compact walk of a round-trippable tree decodes to its lifted
denotation. -/
theorem pyValue_dumps_roundtrip
    (ft : Zigolean.CPython.FloatText) (pv : Zigolean.Python.PyValue)
    (hr : Zigolean.Python.Dumps.RoundTrips pv) (bs : Bytes)
    (hok : Zigolean.Python.Dumps.encodePyValue
        (floatRenderersOfText ft) Zigolean.Python.Dumps.Options.compact pv =
      .ok bs) :
    Zigolean.JsonCodec.decode bs = some (pyValueValue ft pv) :=
  Zigolean.Python.DumpsLaws.dumps_roundtrip (floatRenderersOfText ft) pv hr
    (fun f hf => by
      simpa [floatRenderersOfText] using ft.rfc f hf)
    bs hok

end Zigolean.Integration
