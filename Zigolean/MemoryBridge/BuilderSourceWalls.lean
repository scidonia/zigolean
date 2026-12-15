/-
Exact source-representation walls for the shipped builder, input and parser
entry points.

Each row names one shipped source feature outside the admitted source model,
with the repository-relative file, exact line anchor and line range.  The
`#eval` check below reads every file at elaboration time and fails elaboration
if an anchor is absent or lies outside the recorded range.

The `utf8SeqLen`, `utf8SeqCp` and `unicodeWidth` slices are no longer wall
rows: `SourceClosure.BuilderScalars` source-encodes and denotes them from the
pinned `python/src/zigolean_dom.zig` slices.  The six `zigolean_json_ext.zig`
row ranges follow the pinned source after the adapter-parity move.  Rows below
name missing Z0 source-encoder/denotation features; the separate MemoryBridge
source-level denotations and memory-safety contracts for tractable rows live in
`BuilderSourceContracts`.
-/
set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zigolean.MemoryBridge

structure BuilderSourceWall where
  symbol : String
  source : String
  lineAnchor : String
  startLine : Nat
  endLine : Nat
  blocker : String
  reason : String
deriving Repr, DecidableEq

def builderInputWalls : List BuilderSourceWall :=
  [ ⟨"retainCached", "python/src/zigolean_dom.zig",
      "pub inline fn retainCached(obj: *PyObject) void {", 92, 96,
      "pointerAliasCast/wrappingAdd/conditionalLaneStore",
      "retainCached: pointer alias cast @ptrCast(&obj.ob_refcnt) to *[2]u32, pointer field address, wrapping +% add, conditional lane store; no Z0 pointer aliasing/layout model"⟩
  , ⟨"newNone", "python/src/zigolean_dom.zig",
      "pub inline fn newNone() Fail!*PyObject {", 970, 973,
      "errorUnion/externCall",
      "newNone: error union Fail!*PyObject and extern CPython singleton call; no source encoder/denotation for builder constructors"⟩
  , ⟨"newTrue", "python/src/zigolean_dom.zig",
      "pub inline fn newTrue() Fail!*PyObject {", 975, 978,
      "errorUnion/externCall",
      "newTrue: error union Fail!*PyObject and extern CPython singleton call; no source encoder/denotation for builder constructors"⟩
  , ⟨"newFalse", "python/src/zigolean_dom.zig",
      "pub inline fn newFalse() Fail!*PyObject {", 980, 983,
      "errorUnion/externCall",
      "newFalse: error union Fail!*PyObject and extern CPython singleton call; no source encoder/denotation for builder constructors"⟩
  , ⟨"newUnsigned", "python/src/zigolean_dom.zig",
      "pub inline fn newUnsigned(v: u64) Fail!*PyObject {", 985, 987,
      "errorUnion/externCall/scalarCast",
      "newUnsigned: error union/orelse, extern CPython call and integer casts; no source encoder/denotation for builder constructors"⟩
  , ⟨"newSigned", "python/src/zigolean_dom.zig",
      "pub inline fn newSigned(v: i64) Fail!*PyObject {", 989, 991,
      "errorUnion/externCall/scalarCast",
      "newSigned: error union/orelse, extern CPython call and integer casts; no source encoder/denotation for builder constructors"⟩
  , ⟨"newFloat", "python/src/zigolean_dom.zig",
      "pub inline fn newFloat(d: f64) Fail!*PyObject {", 993, 995,
      "errorUnion/externCall/float",
      "newFloat: error union/orelse, extern CPython call and floating-point value; no source encoder/denotation for builder constructors"⟩
  , ⟨"newBigInt", "python/src/zigolean_dom.zig",
      "pub fn newBigInt(doc: [*]const u8, start: u64, len: usize, scratch: *Scratch) Fail!*PyObject {", 1000, 1003,
      "errorUnion/pointerSlice",
      "newBigInt: error union, option unwrap .?, pointer/slice state and extern CPython calls; no source encoder/denotation for builder constructors"⟩
  , ⟨"newFloatLexeme", "python/src/zigolean_dom.zig",
      "pub fn newFloatLexeme(doc: [*]const u8, start: u64, len: usize, scratch: *Scratch) Fail!*PyObject {", 1007, 1012,
      "errorUnion/pointerSlice",
      "newFloatLexeme: error union, option unwrap .?, pointer loads/buffer use and extern CPython calls; no source encoder/denotation for builder constructors"⟩
  , ⟨"newAsciiString", "python/src/zigolean_dom.zig",
      "pub inline fn newAsciiString(p: [*]const u8, len: usize) Fail!*PyObject {", 1016, 1031,
      "errorUnion/pointerCast/memcpy",
      "newAsciiString: error unions/orelse, extern CPython calls, pointer casts, @memcpy and slice stores; no source encoder/denotation for builder constructors"⟩
  , ⟨"newUtf8String", "python/src/zigolean_dom.zig",
      "pub fn newUtf8String(p: [*]const u8, len: usize) Fail!*PyObject {", 1033, 1035,
      "errorUnion/pointerSlice",
      "newUtf8String: error union and pointer/slice delegation to the UTF-8 scan path; no source encoder/denotation for builder constructors"⟩
  , ⟨"newUnicodeKnown", "python/src/zigolean_dom.zig",
      "pub fn newUnicodeKnown(p: [*]const u8, byte_len: usize, nchars: usize, maxchar: u32) Fail!*PyObject {", 1065, 1101,
      "errorUnion/alignmentCast/pointerCast/sliceStore",
      "newUnicodeKnown: error unions/orelse, extern CPython calls, pointer and alignment casts, slice/array stores and @memcpy; no source encoder/denotation for builder constructors"⟩
  , ⟨"newEmptyList", "python/src/zigolean_dom.zig",
      "pub inline fn newEmptyList() Fail!*PyObject {", 1106, 1108,
      "errorUnion/externCall",
      "newEmptyList: error union Fail!*PyObject and extern CPython call; no source encoder/denotation for builder constructors"⟩
  , ⟨"newEmptyDict", "python/src/zigolean_dom.zig",
      "pub inline fn newEmptyDict() Fail!*PyObject {", 1110, 1112,
      "errorUnion/externCall",
      "newEmptyDict: error union Fail!*PyObject and extern CPython call; no source encoder/denotation for builder constructors"⟩
  , ⟨"newUnicodeFromCodes", "python/src/zigolean_dom.zig",
      "pub inline fn newUnicodeFromCodes(codes: [*]const u32, nchars: usize, maxchar: u32) Fail!*PyObject {", 1114, 1145,
      "errorUnion/pointerCast/sliceStore",
      "newUnicodeFromCodes: error unions/orelse, extern CPython calls, pointer casts, slice/array stores and @memcpy; no source encoder/denotation for builder constructors"⟩
  , ⟨"newListFromRefs", "python/src/zigolean_dom.zig",
      "pub inline fn newListFromRefs(items: []const ?*PyObject) Fail!*PyObject {", 1383, 1397,
      "errorUnion/pointerCast/sliceStore",
      "newListFromRefs: error unions, pointer casts and slice stores over a runtime list; no source encoder/denotation for builder constructors"⟩
  , ⟨"newDictFromRefs", "python/src/zigolean_dom.zig",
      "pub inline fn newDictFromRefs(items: []?*PyObject) Fail!*PyObject {", 1402, 1430,
      "errorUnion/externCall/pointerCast/sliceStore",
      "newDictFromRefs: calls PyDict_New/_PyDict_NewPresized, objectHashCached/PyObject_Hash, _PyDict_SetItem_KnownHash and inline release/_Py_Dealloc; error unions, pointer casts, alignment casts and slice clearing; no source encoder/denotation for builder constructors"⟩
  , ⟨"utf8Step", "python/src/zigolean_dom.zig",
      "inline fn utf8Step(p: [*]const u8, i: usize, len: usize) Utf8Step {", 1153, 1157,
      "pointerLoads/recordReturn",
      "utf8Step: pointer loads/indexing, wrapping/overflow checks and record returns outside the admitted scalar subset"⟩
  , ⟨"utf8StepStrict", "python/src/zigolean_dom.zig",
      "pub inline fn utf8StepStrict(p: [*]const u8, i: usize, end: usize) ?Utf8Step {", 1162, 1200,
      "pointerLoads/optionalReturn/bitwiseOps",
      "utf8StepStrict: pointer loads/indexing, shifts/bit masks, optional return and wrapping/overflow checks outside the admitted scalar subset"⟩
  , ⟨"scanUtf8Body", "python/src/zigolean_dom.zig",
      "pub inline fn scanUtf8Body(p: [*]const u8, len: usize) Utf8Body {", 1210, 1222,
      "pointerLoads/recordReturn",
      "scanUtf8Body: pointer loads/indexing, loop state and record returns outside the admitted scalar subset"⟩
  , ⟨"Fused.init", "python/src/zigolean_dom.zig",
      "pub fn init(doc_len: u64) Fused {", 1528, 1533,
      "aggregateLayout/methodReceiver",
      "Fused.init: Fused aggregate construction and document length field; layout not derived from source"⟩
  , ⟨"Fused.deinit", "python/src/zigolean_dom.zig",
      "pub fn deinit(self: *Fused) void {", 1551, 1569,
      "methodReceiver/pointerCapture/freeSlice/defer",
      "Fused.deinit: method receiver, optional pointer captures, releaseRange over the stack range, cache slots and root, free of cache/stack/scratch slices, and aggregate layout"⟩
  , ⟨"Fused.findKey", "python/src/zigolean_dom.zig",
      "pub fn findKey(self: *Fused, p: [*]const u8, len: usize) ?*PyObject {", 1573, 1595,
      "methodReceiver/optionalCapture/pointerIndexedArray",
      "Fused.findKey: method receiver, optional pointer captures, pointer-indexed optional cache arrays and std.mem.eql over cache slots"⟩
  , ⟨"Fused.rememberKey", "python/src/zigolean_dom.zig",
      "pub fn rememberKey(self: *Fused, p: [*]const u8, len: usize, obj: *PyObject) void {", 1600, 1609,
      "methodReceiver/pointerCapture/retainCachedCall",
      "Fused.rememberKey: method receiver, keyCache capture, cache-entry slot write and retainCached call"⟩
  , ⟨"Fused.keyCache", "python/src/zigolean_dom.zig",
      "fn keyCache(self: *Fused) ?*KeyCache {", 1611, 1621,
      "methodReceiver/optionalPointerCapture",
      "Fused.keyCache: method receiver, conditional optional pointer capture over Fused fields and result optional"⟩
  , ⟨"Fused.cacheUsable", "python/src/zigolean_dom.zig",
      "pub inline fn cacheUsable(self: *const Fused) bool {", 1626, 1630,
      "methodReceiver/optionalCapture",
      "Fused.cacheUsable: const method receiver, optional pointer capture and cache layout fields"⟩
  , ⟨"Fused.releaseRange", "python/src/zigolean_dom.zig",
      "fn releaseRange(self: *Fused, start: usize, len: usize) void {", 1632, 1640,
      "methodReceiver/sliceFor/pointerIndexedOptional",
      "Fused.releaseRange: method receiver, for over stack slice, pointer-indexed optional stack slots and retain/release calls"⟩
  , ⟨"Fused.ensure", "python/src/zigolean_dom.zig",
      "fn ensure(self: *Fused, need: usize) Fail!void {", 1642, 1662,
      "methodReceiver/errorUnion/stdMem/allocFree",
      "Fused.ensure: method receiver, error union, std.mem.maxInt, error/realloc handling, @memcpy and alloc/free slices"⟩
  , ⟨"Fused.pushBuilt", "python/src/zigolean_dom.zig",
      "pub inline fn pushBuilt(self: *Fused, built: Fail!*PyObject) Fail!void {", 1689, 1695,
      "methodReceiver/errorUnion/tryCatch",
      "Fused.pushBuilt: method receiver, error union try/catch, optional unwrap and stack write"⟩
  , ⟨"Fused.reserve", "python/src/zigolean_dom.zig",
      "pub fn reserve(self: *Fused, need: usize) Fail!void {", 1700, 1702,
      "methodReceiver/errorUnion",
      "Fused.reserve: method receiver, error union and delegation to ensure"⟩
  , ⟨"Fused.pushCached", "python/src/zigolean_dom.zig",
      "pub inline fn pushCached(self: *Fused, obj: *PyObject) Fail!void {", 1708, 1718,
      "methodReceiver/optionalCapture/retainCachedCall",
      "Fused.pushCached: method receiver, optional pointer capture, try ensure before retain, retainCached at root or stack push"⟩
  , ⟨"Fused.push", "python/src/zigolean_dom.zig",
      "inline fn push(self: *Fused, value: ?*PyObject) Fail!void {", 1720, 1736,
      "methodReceiver/optionalUnwrap/errorUnion",
      "Fused.push: method receiver, optional argument unwrap, error union, stack/cache slot writes and trap/failure path"⟩
  , ⟨"Fused.begin", "python/src/zigolean_dom.zig",
      "inline fn begin(self: *Fused, is_object: bool) Fail!void {", 1738, 1746,
      "methodReceiver/errorUnion",
      "Fused.begin: method receiver, error union, stack mark push and nesting-depth write"⟩
  , ⟨"Fused.beginArray", "python/src/zigolean_dom.zig",
      "pub inline fn beginArray(self: *Fused) Fail!void {", 1748, 1750,
      "methodReceiver/errorUnion",
      "Fused.beginArray: method receiver, error union and delegation to begin"⟩
  , ⟨"Fused.buildList", "python/src/zigolean_dom.zig",
      "inline fn buildList(self: *Fused, start: usize, len: usize) Fail!*PyObject {", 1756, 1758,
      "methodReceiver/errorUnion",
      "Fused.buildList: method receiver, error union and list construction over the stack range"⟩
  , ⟨"Fused.buildDict", "python/src/zigolean_dom.zig",
      "inline fn buildDict(self: *Fused, start: usize, pairs: usize) Fail!*PyObject {", 1760, 1762,
      "methodReceiver/errorUnion",
      "Fused.buildDict: method receiver, error union and dict construction over the stack range"⟩
  , ⟨"Fused.end", "python/src/zigolean_dom.zig",
      "inline fn end(self: *Fused, is_object: bool) Fail!void {", 1764, 1782,
      "methodReceiver/optionalCapture/errorUnion",
      "Fused.end: method receiver, optional pointer captures, error unions, stack range releases and aggregate result writes"⟩
  , ⟨"Fused.finishValue", "python/src/zigolean_dom.zig",
      "pub fn finishValue(self: *Fused) Fail!*PyObject {", 1794, 1804,
      "methodReceiver/optionalCapture/errorUnion",
      "Fused.finishValue: method receiver, optional pointer capture, error union, pending-root commit and result return"⟩
  , ⟨"KeyCache", "python/src/zigolean_dom.zig",
      "const KeyCache = struct {", 1490, 1497,
      "aggregateLayout/pointerFields",
      "KeyCache: array-of-optional-struct aggregate layout with pointer fields not derived from source; only supplied layout facts or encoded scalar fields would apply"⟩
  , ⟨"Py_buffer", "python/src/zigolean_json_ext.zig",
      "const Py_buffer = extern struct {", 60, 72,
      "externStructLayout",
      "Py_buffer: C ABI aggregate layout not derived from source"⟩
  , ⟨"raiseFusedFailure", "python/src/zigolean_json_ext.zig",
      "fn raiseFusedFailure(out: *sink.Outcome) void {", 904, 911,
      "errorSwitch/externCall/aggregateLayout",
      "raiseFusedFailure: switch over error status, PyErr_* C calls and sink.Outcome fields"⟩
  , ⟨"DocView.deinit", "python/src/zigolean_json_ext.zig",
      "fn deinit(self: *DocView) void {", 929, 931,
      "methodReceiver/optionalPointerCapture/externCall",
      "DocView.deinit: method receiver, optional pointer capture if (self.buffer) |*b| and PyBuffer_Release extern call"⟩
  , ⟨"isSubtype", "python/src/zigolean_json_ext.zig",
      "fn isSubtype(obj: *PyObject, t: *PyTypeObject) bool {", 938, 941,
      "alignmentCast/pointerFieldRead/orelse/externCall",
      "isSubtype: @ptrCast(@alignCast(...)), pointer field read obj.ob_type, orelse and extern PyType_IsSubtype"⟩
  , ⟨"docView", "python/src/zigolean_json_ext.zig",
      "inline fn docView(obj: ?*PyObject) ?DocView {", 945, 1020,
      "optionalArgument/subtypeDispatch/externCalls/zeroes/optionalUnwrap/casts/returns",
      "docView: optional argument orelse, exact-type/subtype dispatch, extern CPython calls (PyErr_*, PyUnicode_AsUTF8AndSize, PyByteArray_AsString/Size, PyObject_GetBuffer, PyBuffer_Release), direct PyVarObject/PyBytes data reads, std.mem.zeroes(Py_buffer), optional unwrap p.?/buffer.buf.?, @ptrCast, integer casts and branch returns; pinned SourceSlices slice with no source-denotation row"⟩
  , ⟨"fusedLoads", "python/src/zigolean_json_ext.zig",
      "inline fn fusedLoads(args: [*]const ?*PyObject) ?*PyObject {", 1028, 1052,
      "defer/optionalOrelse/externCall/sinkOutcome",
      "fusedLoads: defer view.deinit(), optional orelse, extern zigolean_fused_materialize, sink.Outcome initialization/fields and raiseFusedFailure"⟩
  , ⟨"zigolean_fused_materialize", "python/src/zigolean_json_ext.zig",
      "extern fn zigolean_fused_materialize(", 1227, 1231,
      "externBoundary/ABI",
      "zigolean_fused_materialize: cross-module extern boundary/ABI and hidden export call"⟩
  , ⟨"zigolean_tiny_materialize", "python/src/zigolean_fused_ext.zig",
      "extern fn zigolean_tiny_materialize(doc: [*]const u8, n: u64) ?*PyObject;", 64, 64,
      "externBoundary/ABI",
      "zigolean_tiny_materialize: tiny-builder extern boundary called from materializeInner; no exact row for this extern declaration/call contract in the existing parser wall manifest"⟩ ]

theorem builderInputWalls_nonempty : builderInputWalls.length > 0 := by
  decide

theorem builderInputWalls_count : builderInputWalls.length = 47 := by
  decide

/-- Exact Z0 source-model features still required by each builder/input/parser
wall row.  This is the residual feature census reported to the parser/source
closure lane; it does not change the 47 anchored source rows. -/
def builderInputWallZ0Features : List (String × List String) :=
  [ ⟨"retainCached",
      ["pointer-field-address", "extern-struct-layout", "ptr-alias-cast",
       "wrapping-add", "conditional-lane-store"]⟩
  , ⟨"newNone",
      ["error-union-return", "extern-call", "extern-global-address"]⟩
  , ⟨"newTrue",
      ["error-union-return", "extern-call", "extern-global-address"]⟩
  , ⟨"newFalse",
      ["error-union-return", "extern-call", "extern-global-address"]⟩
  , ⟨"newUnsigned",
      ["error-union-return", "extern-call", "orelse-error-coercion",
       "integer-cast"]⟩
  , ⟨"newSigned",
      ["error-union-return", "extern-call", "orelse-error-coercion",
       "integer-cast"]⟩
  , ⟨"newFloat",
      ["error-union-return", "extern-call", "orelse-error-coercion", "f64"]⟩
  , ⟨"newBigInt",
      ["error-union-return", "try-stmt", "pointer-slice", "local-call",
       "extern-call", "orelse-error-coercion"]⟩
  , ⟨"newFloatLexeme",
      ["error-union-return", "try-stmt", "pointer-slice", "local-call",
       "extern-call", "extern-call-result-test", "f64"]⟩
  , ⟨"newAsciiString",
      ["error-union-return", "extern-call", "orelse-error-coercion",
       "ptr-cast", "size-of", "memcpy", "slice-store", "while-loop"]⟩
  , ⟨"newUtf8String",
      ["error-union-return", "extern-call", "orelse-error-coercion",
       "int-cast", "pointer-slice"]⟩
  , ⟨"newUnicodeKnown",
      ["error-union-return", "extern-call", "orelse-error-coercion",
       "ptr-cast", "align-cast", "size-of", "memcpy", "slice-store",
       "while-loop"]⟩
  , ⟨"newEmptyList",
      ["error-union-return", "extern-call", "orelse-error-coercion"]⟩
  , ⟨"newEmptyDict",
      ["error-union-return", "extern-call", "orelse-error-coercion"]⟩
  , ⟨"newUnicodeFromCodes",
      ["error-union-return", "extern-call", "orelse-error-coercion",
       "ptr-cast", "align-cast", "size-of", "slice-store", "while-loop",
       "int-cast"]⟩
  , ⟨"newListFromRefs",
      ["error-union-return", "extern-call", "ptr-cast", "align-cast",
       "memcpy", "optional-unwrap"]⟩
  , ⟨"newDictFromRefs",
      ["error-union-return", "extern-call", "ptr-cast", "align-cast",
       "while-loop", "optional-unwrap", "slice-store", "local-call"]⟩
  , ⟨"utf8Step",
      ["local-call", "pointer-load", "record-literal", "if-return",
       "function-return-struct"]⟩
  , ⟨"utf8StepStrict",
      ["optional-return", "null-literal", "switch-expr", "while-loop",
       "pointer-load", "local-call", "bitwise-ops"]⟩
  , ⟨"scanUtf8Body",
      ["local-call", "while-loop", "optional-unwrap", "record-literal",
       "if-return"]⟩
  , ⟨"Fused.init",
      ["aggregate-layout", "struct-defaults", "undefined-field",
       "const-cast", "array-literal-address", "method-receiver"]⟩
  , ⟨"Fused.deinit",
      ["method-receiver", "optional-pointer-capture", "defer", "local-call",
       "extern-call", "free-slice", "for-loop-over-pointer",
       "optional-unwrap"]⟩
  , ⟨"Fused.findKey",
      ["method-receiver", "optional-pointer-capture", "pointer-capture",
       "std-mem-eql", "while-loop", "optional-unwrap",
       "pointer-indexed-array", "int-cast"]⟩
  , ⟨"Fused.rememberKey",
      ["method-receiver", "optional-pointer-capture", "local-call",
       "while-loop", "struct-literal", "slot-store", "int-cast"]⟩
  , ⟨"Fused.keyCache",
      ["method-receiver", "optional-pointer-capture", "local-call",
       "alloc-slice", "memset", "optional-return"]⟩
  , ⟨"Fused.cacheUsable",
      ["method-receiver", "optional-pointer-capture", "orelse-return",
       "pointer-field-read"]⟩
  , ⟨"Fused.releaseRange",
      ["method-receiver", "while-loop", "optional-pointer-capture",
       "slice-stack-index", "optional-unwrap", "extern-call",
       "null-store"]⟩
  , ⟨"Fused.ensure",
      ["method-receiver", "error-union-return", "try-stmt",
       "std-math-maxInt", "alloc-slice", "alloc-free", "memcpy",
       "slice-store", "while-loop", "field-store", "if-return"]⟩
  , ⟨"Fused.pushBuilt",
      ["method-receiver", "error-union-return", "try-catch",
       "optional-unwrap", "local-call"]⟩
  , ⟨"Fused.reserve",
      ["method-receiver", "error-union-return", "try-stmt", "local-call"]⟩
  , ⟨"Fused.pushCached",
      ["method-receiver", "optional-pointer-capture", "error-union-return",
       "try-stmt", "local-call", "field-store"]⟩
  , ⟨"Fused.push",
      ["method-receiver", "optional-unwrap", "error-union-return",
       "try-catch", "field-store"]⟩
  , ⟨"Fused.begin",
      ["method-receiver", "error-union-return", "array-field-store",
       "aggregate-literal"]⟩
  , ⟨"Fused.beginArray",
      ["method-receiver", "error-union-return", "local-call"]⟩
  , ⟨"Fused.buildList",
      ["method-receiver", "error-union-return", "slice-range",
       "local-call"]⟩
  , ⟨"Fused.buildDict",
      ["method-receiver", "error-union-return", "slice-range",
       "local-call"]⟩
  , ⟨"Fused.end",
      ["method-receiver", "optional-pointer-capture", "error-union-return",
       "local-call", "optional-unwrap", "array-field-read", "null-store",
       "try-stmt"]⟩
  , ⟨"Fused.finishValue",
      ["method-receiver", "optional-pointer-capture", "error-union-return",
       "local-call", "optional-unwrap", "field-store"]⟩
  , ⟨"KeyCache",
      ["aggregate-layout", "optional-array-field", "pointer-fields"]⟩
  , ⟨"Py_buffer",
      ["extern-struct-layout", "optional-pointer-fields", "extern-struct-abi"]⟩
  , ⟨"raiseFusedFailure",
      ["switch-stmt", "error-set-switch", "extern-call",
       "aggregate-layout", "local-call"]⟩
  , ⟨"DocView.deinit",
      ["method-receiver", "optional-pointer-capture", "extern-call"]⟩
  , ⟨"isSubtype",
      ["align-cast", "ptr-cast", "pointer-field-read", "orelse-return",
       "extern-call"]⟩
  , ⟨"docView",
      ["optional-argument", "orelse-return", "local-call", "extern-call",
       "std-mem-zeroes", "optional-unwrap", "ptr-cast", "int-cast",
       "pointer-field-read", "extern-global-address", "defer"]⟩
  , ⟨"fusedLoads",
      ["defer", "optional-orelse", "extern-call", "aggregate-layout",
       "local-call"]⟩
  , ⟨"zigolean_fused_materialize",
      ["extern-fn-decl", "extern-call", "abi-boundary"]⟩
  , ⟨"zigolean_tiny_materialize",
      ["extern-fn-decl", "extern-call", "abi-boundary"]⟩ ]

theorem builderInputWallZ0Features_cover :
    (builderInputWallZ0Features.map Prod.fst) =
      builderInputWalls.map (fun w => w.symbol) := by decide

theorem builderInputWallZ0Features_count :
    builderInputWallZ0Features.length = 47 := by decide

/-- Find the first 1-indexed line of `src` containing `anchor`, or `none`. -/
private def findAnchorLine? (src anchor : String) : Option Nat :=
  let rec go (lines : List String) (i : Nat) : Option Nat :=
    match lines with
    | [] => none
    | line :: rest =>
        if (line.splitOn anchor).length > 1 then some i else go rest (i + 1)
  go (src.splitOn "\n") 1

-- Every wall anchor occurs at its recorded line range in the working file.
#eval do
  for w in builderInputWalls do
    let src ← IO.FS.readFile w.source
    match findAnchorLine? src w.lineAnchor with
    | none =>
        throw (IO.userError
          s!"Builder source wall anchor missing: {w.source} :: {w.lineAnchor}")
    | some n =>
        if n < w.startLine || w.endLine < n then
          throw (IO.userError
            s!"Builder source wall anchor line out of range: {w.source}:{n} not in [{w.startLine}, {w.endLine}] :: {w.lineAnchor}")
  IO.println s!"Builder/input source walls: {builderInputWalls.length} rows, all anchors and line ranges present"

end Zigolean.MemoryBridge
