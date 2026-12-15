/-
R8 remaining-wall manifest, supplementing `SourceClosure.wallRows`.

The source-refinement theorems landed for the shipped integer, string, escape,
cursor, buffer, guard and option-bit slices, the decimal text range checks and
receiver methods `open`/`intMagnitude`/`intDecimal`/`stringValue` in
`DecimalTextSource` and `EncoderMethodsSource`, the remaining non-float
receiver methods (`deinit`, `top`, `close`, the bracket writers, `nullValue`,
`boolValue`) and the cursor newline/bracket writers in `EncoderTailSource`, the
pinned `optionFromObject` branch trace, the pinned snapshot
capture/release source loop denotations and refinement, in
`Zigolean.CPython.AdapterRefinement`, the pinned `unicodeSpan` /
`longTag` / `longDigits` byte-memory and alignment denotations in
`Zigolean.CPython.LayoutSource`, the `pow10_f64` table and `Encoder` declaration
denotations plus `appendShortFloat`/`floatValue`/`putFloat` control and
renderer-policy refinements in `EncoderFloatSource`, the pinned key-text
reformatting denotation and refinement in `EncoderFloatKeySource`, the pinned
short-form search and integer-rounding branch denotations in
`EncoderFloatSearchSource`, the source-level `copyBytes` block loop denotation
in `Encoder.CopySource`, the source-level `encodeInt`/`encodeScalar` layout
dispatch, `encodeIntSlow` and `unicodeSpanUncached` wrapper, `raiseEncodeError`
table and `encodeDocument` retry-control denotation in
`Zigolean.CPython.AdapterSource`, the CPython entry `pyDumps` and `typeName`
pins plus the six call-boundary closure theorems in
`Zigolean.CPython.AdapterEntryClosure`, the layout-probe and adapter-type-fetch
models in `Zigolean.CPython.ProbeSource`, the direct bytes-sink probe and
ownership transitions in `Zigolean.CPython.SinkSource`, the split/combined/slow
`DictWalker` gate and traversal in `Zigolean.CPython.DictWalkSource`, and the
adapter-kind object-key dispatch in `Zigolean.CPython.KeyBodySource`, do not
cover the forms below.  Each row pins a source form that is still outside the
Z0 source denotation or outside the repository's CPython model, with its
working-file anchor and the reason.  `#eval` checks every anchor against the
working files.  No row is a theorem assumption.  The modules named above each
state the CPython, allocator and compiler boundary their abstract observations
leave external; the rows below are the forms still left unrefined.

The three remaining rows split into two groups:

* `python/src/zigolean_dumps.zig`: the concrete `std.fmt.float.render`
  scientific renderer and the abstract f64 IEEE binary64
  arithmetic/comparison/conversion primitives behind the supplied
  `FloatRenderers`/`roundToInteger`/`writeShortFloat` observations remain the
  float realization boundary; source control flow and byte output are pinned
  and denoted in `EncoderFloatKeySource` and `EncoderFloatSearchSource`.
* `python/src/zigolean_json_ext.zig`: adapter traversal uses CPython
  attribute/call APIs (`CPython.Options` models the adapter graph), and the
  container-copy capability branch remains outside the source model
  (`AdapterSource` retains the retry-control denotation).  The CPython 3.12
  x86-64 ABI, the interpreter call semantics and the Zig compiler's lowering
  remain external.
-/
import Zigolean.Theory.ZigSubset.SourceClosure.Walls

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zigolean.Theory.ZigSubset.Encoder

open Zigolean.Theory.ZigSubset.SourceClosure

/-- The R8 remaining-wall manifest. -/
def r8Walls : List WallRow :=
  [ -- Concrete scientific renderer and f64 primitive realization boundary.
    { kind := .floatFormat
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "try self.appendBytes(text);"
      status := "wall"
      reason := "Cursor.putFloat's appendBytes fallback uses the concrete std.fmt.float.render scientific renderer and the abstract f64 IEEE binary64 arithmetic/comparison/conversion primitives behind the FloatRenderers/roundToInteger/writeShortFloat observations; source control flow and byte output are pinned and denoted in EncoderFloatKeySource and EncoderFloatSearchSource" },
    -- Adapter traversal and container-copy CPython boundary.
    { kind := .externBoundary
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "fn encodeAdapter(comptime mode: Walk, ctx: *EncodeCtx, obj: *PyObject) EncodeFailure!void {"
      status := "wall"
      reason := "adapter traversal calls CPython attribute/call APIs for datetime, UUID, enum and dataclass objects; CPython.Options models the adapter graph and dispatch" },
    { kind := .externBoundary
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "fn encodeDocument("
      status := "wall"
      reason := "AdapterSource pins the two-pass NeedsSnapshot retry and capability reset; the container-copy capability branch (capable snapshot/PyDict_Copy selection, encodeArrayNested/encodeDictNested, and the capability-gated NeedsSnapshot sites) remains outside the source model" }
  ]

/-- Every row has a nonempty source, anchor, status and reason. -/
theorem r8Walls_fields :
    r8Walls.all (fun r => !r.source.isEmpty && !r.lineAnchor.isEmpty &&
      !r.status.isEmpty && !r.reason.isEmpty) = true := by decide +kernel

/-- The manifest carries both encoder-source and CPython-adapter walls. -/
theorem r8Walls_length : r8Walls.length = 3 := by decide

def r8WallSources : List String :=
  ["python/src/zigolean_dumps.zig", "python/src/zigolean_json_ext.zig"]

def r8AnchorsPresent (dumps ext : String) : Bool :=
  r8Walls.all (fun r =>
    r.lineAnchor.length > 0 &&
      (if r.source == "python/src/zigolean_dumps.zig" then
        (dumps.splitOn r.lineAnchor).length > 1
       else if r.source == "python/src/zigolean_json_ext.zig" then
        (ext.splitOn r.lineAnchor).length > 1
       else false))

#eval do
  let dumps ← IO.FS.readFile "python/src/zigolean_dumps.zig"
  let ext ← IO.FS.readFile "python/src/zigolean_json_ext.zig"
  if r8AnchorsPresent dumps ext then
    IO.println s!"R8 remaining walls: {r8Walls.length} rows, all anchors present"
  else
    let missing := r8Walls.filter (fun (r : WallRow) =>
      r.lineAnchor.length == 0 ||
        (if r.source == "python/src/zigolean_dumps.zig" then
          (dumps.splitOn r.lineAnchor).length <= 1
         else if r.source == "python/src/zigolean_json_ext.zig" then
          (ext.splitOn r.lineAnchor).length <= 1
         else true))
    throw (IO.userError s!"R8 wall anchors missing: {missing.length} rows")

#print axioms r8Walls_fields
#print axioms r8Walls_length
#print axioms r8AnchorsPresent

end Zigolean.Theory.ZigSubset.Encoder
