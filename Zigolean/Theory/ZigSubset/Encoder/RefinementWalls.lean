/-
R8 remaining-wall manifest, supplementing `SourceClosure.wallRows`.

The source-refinement theorems landed for the shipped integer, string, escape,
cursor, buffer, guard and option-bit slices, the decimal text range checks and
receiver methods `open`/`intMagnitude`/`intDecimal`/`stringValue` in
`DecimalTextSource` and `EncoderMethodsSource`, the remaining non-float
receiver methods (`deinit`, `top`, `close`, the bracket writers, `nullValue`,
`boolValue`) and the cursor newline/bracket writers in `EncoderTailSource`, the
pinned `optionFromObject` branch trace in `Zigolean.CPython.AdapterRefinement`
and the snapshot capture/release refinement there, and the pinned `unicodeSpan` /
`longTag` / `longDigits` layout denotations in `Zigolean.CPython.LayoutSource`,
do not cover the forms below.  Each row
pins a source form that is still outside the Z0 source denotation or outside
the repository's CPython model, with its working-file anchor and the reason.
`#eval` checks every anchor against the working files.  No row is a theorem
assumption.

The rows split into two groups:

* `python/src/zigolean_dumps.zig`: f64 arithmetic/formatting and `std.fmt`
  (the writer's decimal spelling policy is D1's supplied renderer, not a
  source-encoded algorithm); the `Encoder` struct declaration (its non-float
  fields are modeled by `EncoderState` and its non-float methods are proved in
  `EncoderMethodsSource`/`EncoderTailSource`) and `floatValue`; and the
  repeated SIMD/`std`/method forms already tracked in `SourceClosure.Walls`,
  here recorded at the R8 function boundary when they are part of the
  still-unrefined call graph.
* `python/src/zigolean_json_ext.zig`: CPython object/layout reads, type-object
  dispatch, interpreter calls, private bytes resizing, keyword argument
  parsing, and the adapter traversal that uses them.  The pure models for
  these paths are proved in `Zigolean.CPython.Options` / `PyJson`, the pinned
  option branch trace and pure branch refinements in `AdapterRefinement`, and
  the in-place `unicodeSpan`/`longTag`/`longDigits` layout reads in
  `LayoutSource`; the CPython 3.12 x86-64 ABI, the interpreter call semantics
  and the Zig compiler's lowering remain external.
-/
import Zigolean.Theory.ZigSubset.SourceClosure.Walls

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zigolean.Theory.ZigSubset.Encoder

open Zigolean.Theory.ZigSubset.SourceClosure

/-- The R8 remaining-wall manifest. -/
def r8Walls : List WallRow :=
  [ -- Buffer float-key and decimal-text helpers not source-encoded by Z0.
    { kind := .methodReceiver
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "pub fn appendShortFloat(self: *Buffer, value: f64) EncodeError!bool {"
      status := "wall"
      reason := "method receiver and writeShortFloat f64 short-form selection are not source-denoted" },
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
      reason := "fallback integer spelling calls PyObject_Str/PyUnicode_AsUTF8AndSize and decodes interpreter text" },
    { kind := .externBoundary
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "fn raiseEncodeError(ctx: *EncodeCtx, err: json_encode.EncodeError) void {"
      status := "wall"
      reason := "maps encoder errors to CPython exception objects and formats type names through CPython API" },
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
      lineAnchor := "const pow10_f64 = [16]f64{"
      status := "wall"
      reason := "f64 table literal and floating arithmetic are outside the source denotation" },
    { kind := .floatFormat
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "inline fn roundToInteger(value: f64) f64 {"
      status := "wall"
      reason := "f64 arithmetic and @round are not modeled" },
    { kind := .floatFormat
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "try self.appendBytes(text);"
      status := "wall"
      reason := "Cursor.putFloat falls back to std.fmt.float.render text and appendBytes; std.fmt formatting is not modeled; the D1 model takes a FloatRenderers policy" },
    -- Encoder source: method receivers and still-unrefined methods.
    { kind := .methodReceiver
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "pub const Encoder = struct {"
      status := "wall"
      reason := "the Encoder struct declaration is not encoded as a Z0 struct declaration; its non-float fields are modeled by EncoderState and its non-float methods are proved in EncoderMethodsSource/EncoderTailSource, leaving floatValue below" },
    { kind := .methodReceiver
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "pub fn floatValue(self: *Encoder, value: f64) EncodeError!void {"
      status := "wall"
      reason := "method receiver plus f64/std.fmt formatting are not source-denoted" },
    -- CPython object reads and layout dispatch.
    { kind := .externBoundary
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "inline fn encodeScalar(ctx: *EncodeCtx, obj: *PyObject) EncodeFailure!bool {"
      status := "wall"
      reason := "adapter scalar dispatch reads CPython ob_type/type symbols and object payloads through the CPython 3.12 ABI" },
    { kind := .aggregateLayout
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "inline fn unicodeSpan(obj: *PyObject) ?[]const u8 {"
      status := "wall"
      reason := "LayoutSource pins the branch denotation over CpythonLayout fields, but the raw object state/length/cached field reads at measured offsets and their pointer casts are not modeled as byte-memory/alignment obligations" },
    { kind := .alignmentCast
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "inline fn longTag(obj: *PyObject) usize {"
      status := "wall"
      reason := "LayoutSource proves the tag offset is 16 under the pinned long layout, but the raw aligned usize load from object bytes is not modeled" },
    { kind := .alignmentCast
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "fn longDigits(obj: *PyObject) [*]const u32 {"
      status := "wall"
      reason := "LayoutSource proves the digit-array offset is 24 under the pinned long layout, but the raw aligned pointer cast to the digit array is not modeled" },
    { kind := .externBoundary
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "noinline fn unicodeSpanUncached(obj: *PyObject) ?[]const u8 {"
      status := "wall"
      reason := "falls back to the CPython interpreter API PyUnicode_AsUTF8AndSize, whose call semantics are external" },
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
      reason := "per-occurrence retain semantics are proved over M1 Mem and CPython Heap in AdapterRefinement; the pointer-array malloc and Py_IncRef calls are CPython/allocator boundary" },
    { kind := .externBoundary
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "fn releaseRefs(snap: RefSnapshot) void {"
      status := "wall"
      reason := "per-occurrence release semantics are proved over M1 Mem and CPython Heap in AdapterRefinement; Py_DecRef/free are CPython/allocator boundary" },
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
      reason := "the two-pass NeedsSnapshot retry and container-copy capability branch are not source-encoded as a Z0 program" },
    { kind := .externBoundary
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "fn pyDumps(_: ?*PyObject, args: [*]const ?*PyObject, nargs: isize, kwnames: ?*PyObject) callconv(.c) ?*PyObject {"
      status := "wall"
      reason := "METH_FASTCALL CPython entry signature, keyword tuple parsing and exception mapping are C ABI boundary" },
    -- The remaining SIMD helper source form used by the string paths.
    { kind := .simdVector
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "inline fn copyBytes(dst: [*]u8, src: []const u8) void {"
      status := "wall"
      reason := "SIMD block copies are modeled only by the named CopyWall contract with a byte-wise M1 realization" } ]

/-- Every row has a nonempty source, anchor, status and reason. -/
theorem r8Walls_fields :
    r8Walls.all (fun r => !r.source.isEmpty && !r.lineAnchor.isEmpty &&
      !r.status.isEmpty && !r.reason.isEmpty) = true := by decide +kernel

/-- The manifest carries both encoder-source and CPython-adapter walls. -/
theorem r8Walls_length : r8Walls.length = 29 := by decide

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
