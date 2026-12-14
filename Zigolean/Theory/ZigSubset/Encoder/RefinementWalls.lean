/-
R8 remaining-wall manifest, supplementing `SourceClosure.wallRows`.

The source-refinement theorems landed for the shipped integer, string, escape,
cursor, buffer, guard and option-bit slices, the decimal text range checks and
receiver methods `open`/`intMagnitude`/`intDecimal`/`stringValue` in
`DecimalTextSource` and `EncoderMethodsSource`, the remaining non-float
receiver methods (`deinit`, `top`, `close`, the bracket writers, `nullValue`,
`boolValue`) and the cursor newline/bracket writers in `EncoderTailSource`, the
pinned `optionFromObject` branch trace, and the pinned snapshot
capture/release source loop denotations and refinement, in
`Zigolean.CPython.AdapterRefinement`, the pinned `unicodeSpan` /
`longTag` / `longDigits` byte-memory and alignment denotations in
`Zigolean.CPython.LayoutSource`, the `pow10_f64` table and `Encoder` declaration
denotations plus `appendShortFloat`/`floatValue`/`putFloat` control and
renderer-policy refinements in `EncoderFloatSource`, the source-level
`copyBytes` block loop denotation in `Encoder.CopySource`, and the
source-level `encodeInt`/`encodeScalar` layout dispatch, `encodeIntSlow` and
`unicodeSpanUncached` wrapper, `raiseEncodeError` table and `encodeDocument`
retry-control denotation in `Zigolean.CPython.AdapterSource`, do not cover the
forms below.  Each row pins a source form that is still outside the Z0
source denotation or outside the repository's CPython model, with its
working-file anchor and the reason.  `#eval` checks every anchor against the
working files.  No row is a theorem assumption.

The rows split into two groups:

* `python/src/zigolean_dumps.zig`: the remaining f64 arithmetic/short-form
  search (`keyFloatText`, `writeShortFloat`, `roundToInteger`) and the concrete
  `std.fmt` scientific renderer boundary behind the supplied `FloatRenderers`
  policy.
* `python/src/zigolean_json_ext.zig`: CPython object/type-object reads,
  interpreter calls, private bytes resizing, keyword argument parsing, and the
  adapter traversal that uses them.  The pure models for these paths are
  proved in `Zigolean.CPython.Options` / `PyJson`, the pinned option branch
  trace and pure branch refinements in `AdapterRefinement`, the in-place
  `unicodeSpan`/`longTag`/`longDigits` byte reads and `CpythonLayout` offsets
  in `LayoutSource`, and the scalar/long-layout, call-wrapper, exception-table
  and retry-control denotations in `AdapterSource`; the CPython 3.12 x86-64
  ABI, the interpreter call semantics and the Zig compiler's lowering remain
  external.
-/
import Zigolean.Theory.ZigSubset.SourceClosure.Walls

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zigolean.Theory.ZigSubset.Encoder

open Zigolean.Theory.ZigSubset.SourceClosure

/-- The R8 remaining-wall manifest. -/
def r8Walls : List WallRow :=
  [ -- Buffer float-key helper not source-encoded by Z0.
    { kind := .floatFormat
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "pub fn keyFloatText(out: *[key_text_cap]u8, value: f64) EncodeError![]const u8 {"
      status := "wall"
      reason := "float key text reformatting uses f64 formatting/std.mem and is witnessed only by the D1 key-text policy" },
    -- Encode adapter helpers outside the source model.
    { kind := .externBoundary
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "fn fetchAdapterTypes() void {"
      status := "wall"
      reason := "adapter type discovery imports CPython modules/types and reads type dictionaries; CPython API boundary" },
    { kind := .externBoundary
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "fn encodeIntSlow(ctx: *EncodeCtx, obj: *PyObject) EncodeFailure!void {"
      status := "wall"
      reason := "AdapterSource pins the wrapper and proves its release/length/error path to intDecimal or PyFailure; PyObject_Str/PyUnicode_AsUTF8AndSize call semantics and interpreter decimal conversion remain CPython boundary" },
    { kind := .externBoundary
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "fn raiseEncodeError(ctx: *EncodeCtx, err: json_encode.EncodeError) void {"
      status := "wall"
      reason := "AdapterSource pins the switch table and matches DumpsError classes/messages; PyErr_NoMemory/PyErr_Format/PyErr_SetString and typeName remain CPython API boundary" },
    -- `optionFromObject` branches are pinned and source-denoted in
    -- AdapterRefinement; the function-level CPython read/call boundary is the
    -- remaining row below.
    -- Encoder source: float rendering and arithmetic.
    { kind := .floatFormat
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "fn writeShortFloat(p: [*]u8, value: f64) ?usize {"
      status := "wall"
      reason := "shortest-float selection uses f64 arithmetic/comparison and @floatFromInt; Z0 models f64 only as a bit pattern" },
    { kind := .floatFormat
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "inline fn roundToInteger(value: f64) f64 {"
      status := "wall"
      reason := "f64 arithmetic and @round are not modeled" },
    { kind := .floatFormat
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "try self.appendBytes(text);"
      status := "wall"
      reason := "Cursor.putFloat's appendBytes fallback uses the concrete std.fmt.float.render scientific renderer (the same renderer appears in Encoder.floatValue); its realization remains the supplied FloatRenderers policy boundary, while the source control flow and buffer/cursor writes are refined in EncoderFloatSource" },
    -- CPython object reads and layout dispatch.
    { kind := .externBoundary
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "noinline fn unicodeSpanUncached(obj: *PyObject) ?[]const u8 {"
      status := "wall"
      reason := "AdapterSource pins the wrapper and proves its pointer/length result from the call outcome; PyUnicode_AsUTF8AndSize call semantics remain external" },
    { kind := .externBoundary
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "fn detectUnicodeLayout() void {"
      status := "wall"
      reason := "runtime probe of the interpreter's Unicode layout calls CPython allocation/string APIs and compares raw addresses" },
    { kind := .externBoundary
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "fn detectLongLayout() void {"
      status := "wall"
      reason := "runtime probe of the tagged PyLong layout calls PyLong_FromLongLong/Py_DecRef and reads raw words" },
    -- Adapter options, snapshot and entry boundary.
    { kind := .externBoundary
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "fn optionFromObject(obj: ?*PyObject) ?json_encode.Options {"
      status := "wall"
      reason := "the pinned branch trace and pure option bits/refusal refinement are proved in AdapterRefinement with the slow-path bitcast modeled as the nonnegative value's Int.toNat; CPython object reads, PyErr_SetString/PyLong_AsLongLongAndOverflow calls and the pending-exception return are ABI boundary" },
    { kind := .externBoundary
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "fn snapshotRefs(items: [*]*PyObject, count: usize) EncodeFailure!RefSnapshot {"
      status := "wall"
      reason := "the pinned source loop denotation over the CPython Heap and the per-occurrence retain semantics over M1 Mem and CPython Heap are proved in AdapterRefinement; the pointer-array malloc and Py_IncRef calls are CPython/allocator boundary" },
    { kind := .externBoundary
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "fn releaseRefs(snap: RefSnapshot) void {"
      status := "wall"
      reason := "the pinned source loop denotation over the CPython Heap and the per-occurrence release semantics over M1 Mem and CPython Heap are proved in AdapterRefinement; Py_DecRef/free are CPython/allocator boundary" },
    { kind := .externBoundary
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "var bytes_sink_ready: bool = false;"
      status := "wall"
      reason := "private _PyBytes_Resize and PyBytes_* sink setup are CPython private-API boundary; the OwnerContract model is proved on M1" },
    { kind := .externBoundary
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "fn grow(ctx: *anyopaque, old: ?[*]u8, len: usize, new_cap: usize) ?[*]u8 {"
      status := "wall"
      reason := "BytesSink.grow invokes the private bytes resize and object allocation; CPython storage ownership is external" },
    { kind := .aggregateLayout
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "const DictWalker = struct {"
      status := "wall"
      reason := "combined/split dict table walk reads CPython 3.12 PyDictKeysObject layouts and entries directly" },
    { kind := .externBoundary
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "fn encodeAdapter(comptime mode: Walk, ctx: *EncodeCtx, obj: *PyObject) EncodeFailure!void {"
      status := "wall"
      reason := "adapter traversal calls CPython attribute/call APIs for datetime, UUID, enum and dataclass objects; CPython.Options models the adapter graph and dispatch" },
    { kind := .externBoundary
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "fn keyBody("
      status := "wall"
      reason := "key dispatch reads CPython types/attributes and calls PyType_IsSubtype/PyObject_GetAttrString; CPython.Options models KeyValue/key eligibility" },
    { kind := .externBoundary
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "fn encodeDocument("
      status := "wall"
      reason := "AdapterSource pins the two-pass NeedsSnapshot retry and capability reset; the container-copy capability branch (capable snapshot/PyDict_Copy selection, encodeArrayNested/encodeDictNested, and the capability-gated NeedsSnapshot sites) remains outside the source model" },
    { kind := .externBoundary
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "fn pyDumps(_: ?*PyObject, args: [*]const ?*PyObject, nargs: isize, kwnames: ?*PyObject) callconv(.c) ?*PyObject {"
      status := "wall"
      reason := "METH_FASTCALL CPython entry signature, keyword tuple parsing and exception mapping are C ABI boundary" }
    -- The copyBytes SIMD block loop is source-denoted in Encoder.CopySource
    -- and its M1 realization is CopyWall.
  ]

/-- Every row has a nonempty source, anchor, status and reason. -/
theorem r8Walls_fields :
    r8Walls.all (fun r => !r.source.isEmpty && !r.lineAnchor.isEmpty &&
      !r.status.isEmpty && !r.reason.isEmpty) = true := by decide +kernel

/-- The manifest carries both encoder-source and CPython-adapter walls. -/
theorem r8Walls_length : r8Walls.length = 20 := by decide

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
