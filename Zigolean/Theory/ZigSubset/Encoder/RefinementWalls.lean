/-
R8 remaining-wall manifest, supplementing `SourceClosure.wallRows`.

The source-refinement theorems landed for the shipped integer, string, escape,
cursor, buffer, guard and option-bit slices, together with the adapter option
refinement and the snapshot capture/release refinement in
`Zigolean.CPython.AdapterRefinement`, do not cover the forms below.  Each row
pins a source form that is still outside the Z0 source denotation or outside
the repository's CPython model, with its working-file anchor and the reason.
`#eval` checks every anchor against the working files.  No row is a theorem
assumption.

The rows split into two groups:

* `python/src/zigolean_dumps.zig`: f64 arithmetic/formatting and `std.fmt`
  (the writer's decimal spelling policy is D1's supplied renderer, not a
  source-encoded algorithm); the `Encoder` method receiver and struct fields;
  and the repeated SIMD/`std`/method forms already tracked in
  `SourceClosure.Walls`, here recorded at the R8 function boundary when they
  are part of the still-unrefined call graph.
* `python/src/zigolean_json_ext.zig`: CPython object/layout reads, type-object
  dispatch, interpreter calls, private bytes resizing, keyword argument
  parsing, and the adapter traversal that uses them.  The pure models for
  these paths are proved in `Zigolean.CPython.Options` / `PyJson` and the pure
  branch refinements in `AdapterRefinement`; the CPython 3.12 x86-64 ABI, the
  interpreter call semantics and the Zig compiler's lowering remain external.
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
    { kind := .stdLibrary
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "pub fn decimalWithin53(text: []const u8) bool {"
      status := "wall"
      reason := "decimal-bound check compares interpreter-supplied text with std.mem.order; not source-denoted" },
    { kind := .stdLibrary
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "pub fn decimalWithin64(text: []const u8, negative: bool) bool {"
      status := "wall"
      reason := "asymmetric 64-bit key-range check over interpreter text uses std.mem.order; not source-denoted" },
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
    -- Explicit optionFromObject branch lines called out by the source model.
    { kind := .externBoundary
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "if (!isType(o, @ptrCast(&PyLong_Type))) {"
      status := "wall"
      reason := "exact-type CPython object inspection and Invalid opts exception are CPython boundary" },
    { kind := .externBoundary
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "if (sign == 2) {"
      status := "wall"
      reason := "tagged-long sign check depends on longTag layout and CPython 3.12 PyLong representation" },
    { kind := .externBoundary
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "if (PyErr_Occurred() != null) return null;"
      status := "wall"
      reason := "active interpreter exception from PyLong_AsLongLongAndOverflow is preserved by returning null with no Invalid opts; outside the pure DumpsError model" },
    { kind := .externBoundary
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "if (overflow < 0 or (overflow == 0 and value < 0)) {"
      status := "wall"
      reason := "interpreter overflow/negative classification and Invalid opts exception are CPython boundary" },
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
      reason := "the Encoder struct and methods are not source-encoded by Z0; their scalar sub-calls are proved at the Buffer/Cursor/Scalar layer" },
    { kind := .methodReceiver
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "pub fn intDecimal(self: *Encoder, value: []const u8) EncodeError!void {"
      status := "wall"
      reason := "interpreter-supplied decimal text and decimalWithin53's std.mem.order are not source-denoted" },
    { kind := .methodReceiver
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "pub fn floatValue(self: *Encoder, value: f64) EncodeError!void {"
      status := "wall"
      reason := "method receiver plus f64/std.fmt formatting are not source-denoted" },
    { kind := .methodReceiver
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "pub inline fn intMagnitude(self: *Encoder, negative: bool, magnitude: u64) EncodeError!void {"
      status := "wall"
      reason := "the strict-integer guard and buffer append are proved as pure/slice lemmas; the Encoder method receiver itself is not Z0-encoded" },
    { kind := .methodReceiver
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "pub fn stringValue(self: *Encoder, value: []const u8) EncodeError!void {"
      status := "wall"
      reason := "stringValue constructs a local Cursor over self.buf; the receiver and buffer-field address form are not Z0-encoded" },
    { kind := .methodReceiver
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "inline fn open("
      status := "wall"
      reason := "the container open/close methods combine Guard.push with self field writes and pointer arithmetic not modeled in one Z0 program" },
    { kind := .methodReceiver
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "inline fn close("
      status := "wall"
      reason := "method receiver self.top/self.guard.pop/self.has_items and cursor byte writes are not source-denoted as one program" },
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
      reason := "in-place Unicode reads use the measured PyASCIIObject header/state layout; only CpythonLayout assumptions model it" },
    { kind := .externBoundary
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "noinline fn unicodeSpanUncached(obj: *PyObject) ?[]const u8 {"
      status := "wall"
      reason := "falls back to the CPython interpreter API PyUnicode_AsUTF8AndSize, whose call semantics are external" },
    { kind := .alignmentCast
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "inline fn longTag(obj: *PyObject) usize {"
      status := "wall"
      reason := "tagged PyLong read uses a raw aligned pointer cast and the measured CPython 3.12 long layout" },
    { kind := .alignmentCast
      source := "python/src/zigolean_json_ext.zig"
      lineAnchor := "fn longDigits(obj: *PyObject) [*]const u32 {"
      status := "wall"
      reason := "base-2^30 limb pointer arithmetic and alignment are outside the Z0 source denotation" },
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
      reason := "pure option bits/refusal refinement is proved in AdapterRefinement; CPython None/exact-type/non-negative checks and PyErr_SetString/PyLong_AsLongLongAndOverflow calls are ABI boundary" },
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
theorem r8Walls_length : r8Walls.length = 40 := by decide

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
