/-
Exact source-representation walls for the shipped builder, input and parser
entry points.

Each row names one shipped source feature outside the admitted source model,
with the repository-relative file, exact line anchor and line range.  The
`#eval` check below reads every file at elaboration time and fails elaboration
if an anchor is absent or lies outside the recorded range.

The `utf8SeqLen`, `utf8SeqCp` and `unicodeWidth` slices are no longer wall
rows: `SourceClosure.BuilderScalars` source-encodes and denotes them from the
pinned `python/src/zigolean_dom.zig` slices.  Seven builder constructor and
helper rows with exact pins and denotations in `BuilderSourceContracts`
(`newUnsigned`/`newSigned`/`newFloat`, `newEmptyList`/`newEmptyDict`,
`utf8Step` and `DocView.deinit`) are closed and removed from this manifest.
`retainCached`, `newNone`, `newTrue`, `newFalse` and `newUtf8String` remain
walls because their models do not relate the source low-32-bit refcount lane,
pointer alias and conditional store, or the returned string's contents to the
pinned body.  The rows below name the remaining missing source features; the
`builderInputWallZ0Features`
census lists only the features those remaining rows still require, excluding
bare-identifier direct calls, optional/error-union values, value `orelse`,
pointer-valued field access and plain-struct field reads already admitted by
the C1d feature forms (method/qualified call targets remain missing).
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
      "retainCached: pointer alias cast @ptrCast(&obj.ob_refcnt) to *[2]u32, pointer field address, wrapping +% add, conditional lane store and the immortal saturation correspondence; retainCachedModel abstracts the lane update and does not derive it from the pinned body"⟩
  , ⟨"newNone", "python/src/zigolean_dom.zig",
      "pub inline fn newNone() Fail!*PyObject {", 970, 973,
      "externCall/externGlobalAddress/refcountLaneCorrespondence",
      "newNone: Py_IncRef extern call and _Py_NoneStruct global address; the contract uses retainCachedModel, which does not relate the source low 32-bit lane/wrap conditional store to the returned singleton reference"⟩
  , ⟨"newTrue", "python/src/zigolean_dom.zig",
      "pub inline fn newTrue() Fail!*PyObject {", 975, 978,
      "externCall/externGlobalAddress/refcountLaneCorrespondence",
      "newTrue: Py_IncRef extern call and _Py_TrueStruct global address; the contract uses retainCachedModel, which does not relate the source low 32-bit lane/wrap conditional store to the returned singleton reference"⟩
  , ⟨"newFalse", "python/src/zigolean_dom.zig",
      "pub inline fn newFalse() Fail!*PyObject {", 980, 983,
      "externCall/externGlobalAddress/refcountLaneCorrespondence",
      "newFalse: Py_IncRef extern call and _Py_FalseStruct global address; the contract uses retainCachedModel, which does not relate the source low 32-bit lane/wrap conditional store to the returned singleton reference"⟩
  , ⟨"newBigInt", "python/src/zigolean_dom.zig",
      "pub fn newBigInt(doc: [*]const u8, start: u64, len: usize, scratch: *Scratch) Fail!*PyObject {", 1000, 1003,
      "externCall/tryStmt/cStringTransition/pointerString",
      "newBigInt: `try cString` failure propagation, cString scratch ensure/copy/NUL-terminator transition, plus PyLong_FromString extern call and a pointer-to-string content relation; the partial scratch bounds and CPython post do not tie doc/start/len to the returned pointer or model the cString failure branch"⟩
  , ⟨"newFloatLexeme", "python/src/zigolean_dom.zig",
      "pub fn newFloatLexeme(doc: [*]const u8, start: u64, len: usize, scratch: *Scratch) Fail!*PyObject {", 1007, 1012,
      "externCall/tryStmt/cStringTransition/pointerString/floatResultTest",
      "newFloatLexeme: `try cString` failure propagation, cString transition/failure, PyOS_string_to_double pointer content, PyErr_Occurred result test and the newFloat bit conversion are not tied to the pinned doc/start/len inputs; the row remains a wall"⟩
  , ⟨"newAsciiString", "python/src/zigolean_dom.zig",
      "pub inline fn newAsciiString(p: [*]const u8, len: usize) Fail!*PyObject {", 1016, 1031,
      "externCall/unicodeWriteLoop/unicodeStorageLayout/pointerCast/memcpy",
      "newAsciiString: PyUnicode_New extern call, base+@sizeOf(PyASCIIObject) pointer layout, short/long write loops and @memcpy; the UnicodeStorage write bounds assume an external UnicodeStorageAt and do not derive storage from the allocation or tie written code points to p"⟩
  , ⟨"newUtf8String", "python/src/zigolean_dom.zig",
      "pub fn newUtf8String(p: [*]const u8, len: usize) Fail!*PyObject {", 1033, 1035,
      "externCall/pointerSlice/stringContentRelation",
      "newUtf8String: PyUnicode_FromStringAndSize extern call; its post bounds the code-point count and scalar discipline but does not relate the resulting string's code points to the bytes at p within len, so no exact content denotation is closed"⟩
  , ⟨"newUnicodeKnown", "python/src/zigolean_dom.zig",
      "pub fn newUnicodeKnown(p: [*]const u8, byte_len: usize, nchars: usize, maxchar: u32) Fail!*PyObject {", 1065, 1101,
      "externCall/unicodeWriteLoop/unicodeStorageLayout/alignCast",
      "newUnicodeKnown: PyUnicode_New extern call, pointer/alignment casts, compact write loops at 1/2/4-byte units and code-point count bound (the source loop increments o without proving o < nchars); no allocation-to-UnicodeStorageAt correspondence or content denotation"⟩
  , ⟨"newUnicodeFromCodes", "python/src/zigolean_dom.zig",
      "pub inline fn newUnicodeFromCodes(codes: [*]const u32, nchars: usize, maxchar: u32) Fail!*PyObject {", 1114, 1145,
      "externCall/unicodeWriteLoop/unicodeStorageLayout/alignCast/memcpy",
      "newUnicodeFromCodes: PyUnicode_New extern call, code-array pointer reads, width-dependent masking, pointer/alignment casts and @memcpy; no exact content denotation from codes/nchars/maxchar or allocation-to-storage correspondence"⟩
  , ⟨"newListFromRefs", "python/src/zigolean_dom.zig",
      "pub inline fn newListFromRefs(items: []const ?*PyObject) Fail!*PyObject {", 1383, 1397,
      "externCall/listLayout/alignCast/slotStore",
      "newListFromRefs: PyList_New extern call, PyListObject.ob_item layout and slot extent, @ptrCast(@alignCast(list)), optional unwrap of ob_item and slot stores/@memcpy over the runtime item list; no PyListObject storage model in C1d feature forms"⟩
  , ⟨"newDictFromRefs", "python/src/zigolean_dom.zig",
      "pub inline fn newDictFromRefs(items: []?*PyObject) Fail!*PyObject {", 1402, 1430,
      "externCall/hashCacheLayout/itemSlotClear/hashFailureBranch",
      "newDictFromRefs: pairs=items.len/2 and optional unwrap of item slots, objectHashCached/PyObject_Hash and its hash==-1 failure branch, _PyDict_NewPresized, _PyDict_SetItem_KnownHash, release/_PyDealloc and item-slot clearing; DictMultiplicity supplies pair frames and loop composition but no exact source denotation composes hash failure, slot clearing or failure ownership into one theorem"⟩
  , ⟨"utf8StepStrict", "python/src/zigolean_dom.zig",
      "pub inline fn utf8StepStrict(p: [*]const u8, i: usize, end: usize) ?Utf8Step {", 1162, 1200,
      "optionalReturnWrap/pointerLoads/bitwiseOps",
      "utf8StepStrict: optional return of a non-optional struct literal (the C1d optional form adds null and orelse but not the child-to-optional return coercion), switch range assignment, pointer loads/indexing, bitwise masks and bounded loop"⟩
  , ⟨"scanUtf8Body", "python/src/zigolean_dom.zig",
      "pub inline fn scanUtf8Body(p: [*]const u8, len: usize) Utf8Body {", 1210, 1222,
      "optionalOrelseEarlyReturn/pointerLoads/recordReturn",
      "scanUtf8Body: `utf8StepStrict(...) orelse return .{ ... }` needs an early-return operand inside orelse (C1d adds value orelse only), plus record return of Utf8Body and pointer-indexed loop state"⟩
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
      "defer/methodCall/qualifiedCall/earlyReturnOrelse/externCall/sinkOutcome",
      "fusedLoads: defer view.deinit(), `docView(args[0]) orelse return null` early-return orelse, qualified dom.newEmptyList/newEmptyDict/newTrue/newNone/newFalse calls, extern zigolean_fused_materialize, sink.Outcome initialization/fields and raiseFusedFailure"⟩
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

theorem builderInputWalls_count : builderInputWalls.length = 40 := by
  decide

/-- Exact Z0 source-model features still required by each remaining
builder/input/parser wall row.  This is the residual feature census reported to
the parser/source closure lane for the 40 anchored rows still in
`builderInputWalls`. -/
def builderInputWallZ0Features : List (String × List String) :=
  [ ⟨"retainCached",
      ["pointer-field-address", "extern-struct-layout", "ptr-alias-cast",
       "wrapping-add", "conditional-lane-store"]⟩
  , ⟨"newNone",
      ["extern-call", "extern-global-address",
       "refcount-lane-correspondence"]⟩
  , ⟨"newTrue",
      ["extern-call", "extern-global-address",
       "refcount-lane-correspondence"]⟩
  , ⟨"newFalse",
      ["extern-call", "extern-global-address",
       "refcount-lane-correspondence"]⟩
  , ⟨"newBigInt",
      ["extern-call", "try-stmt", "cString-transition", "scratch-slice",
       "pointer-to-string"]⟩
  , ⟨"newFloatLexeme",
      ["extern-call", "try-stmt", "cString-transition", "scratch-slice",
       "pointer-to-string", "float-result-test"]⟩
  , ⟨"newAsciiString",
      ["extern-call", "orelse-early-return", "unicode-write-loop",
       "unicode-storage-layout", "ptr-cast", "size-of", "memcpy"]⟩
  , ⟨"newUtf8String",
      ["extern-call", "pointer-slice", "string-content-relation"]⟩
  , ⟨"newUnicodeKnown",
      ["extern-call", "orelse-early-return", "unicode-write-loop",
       "unicode-storage-layout", "ptr-cast", "align-cast", "size-of"]⟩
  , ⟨"newUnicodeFromCodes",
      ["extern-call", "orelse-early-return", "unicode-write-loop",
       "unicode-storage-layout", "ptr-cast", "align-cast", "size-of",
       "memcpy"]⟩
  , ⟨"newListFromRefs",
      ["extern-call", "orelse-early-return", "list-layout", "ptr-cast",
       "align-cast", "memcpy", "optional-unwrap", "slot-store"]⟩
  , ⟨"newDictFromRefs",
      ["extern-call", "orelse-early-return", "hash-cache-layout",
       "item-slot-clear", "hash-failure-branch", "optional-unwrap",
       "setitem-failure-ownership", "dict-loop-transition"]⟩
  , ⟨"utf8StepStrict",
      ["optional-return-wrap", "switch-range-assign", "while-loop",
       "pointer-load", "bitwise-ops"]⟩
  , ⟨"scanUtf8Body",
      ["optional-orelse-early-return", "while-loop", "optional-unwrap",
       "record-literal", "if-return"]⟩
  , ⟨"Fused.init",
      ["aggregate-layout", "struct-defaults", "undefined-field",
       "const-cast", "array-literal-address", "method-receiver"]⟩
  , ⟨"Fused.deinit",
      ["method-receiver", "method-call", "optional-pointer-capture",
       "defer", "extern-call", "free-slice", "for-loop-over-pointer",
       "optional-unwrap"]⟩
  , ⟨"Fused.findKey",
      ["method-receiver", "orelse-early-return", "optional-pointer-capture",
       "pointer-capture", "std-mem-eql", "while-loop",
       "optional-unwrap", "pointer-indexed-array", "int-cast"]⟩
  , ⟨"Fused.rememberKey",
      ["method-receiver", "method-call", "optional-pointer-capture",
       "while-loop", "struct-literal", "slot-store", "int-cast"]⟩
  , ⟨"Fused.keyCache",
      ["method-receiver", "optional-pointer-capture",
       "alloc-slice", "memset", "optional-return"]⟩
  , ⟨"Fused.cacheUsable",
      ["method-receiver", "optional-pointer-capture", "orelse-return",
       "aggregate-layout"]⟩
  , ⟨"Fused.releaseRange",
      ["method-receiver", "while-loop", "optional-pointer-capture",
       "slice-stack-index", "optional-unwrap", "extern-call",
       "null-store"]⟩
  , ⟨"Fused.ensure",
      ["method-receiver", "try-stmt",
       "std-math-maxInt", "alloc-slice", "alloc-free", "memcpy",
       "slice-store", "while-loop", "field-store", "if-return"]⟩
  , ⟨"Fused.pushBuilt",
      ["method-receiver", "method-call", "try-catch",
       "optional-unwrap"]⟩
  , ⟨"Fused.reserve",
      ["method-receiver", "method-call", "try-stmt"]⟩
  , ⟨"Fused.pushCached",
      ["method-receiver", "method-call", "optional-pointer-capture",
       "try-stmt", "field-store"]⟩
  , ⟨"Fused.push",
      ["method-receiver", "method-call", "optional-unwrap",
       "try-catch", "field-store", "extern-call"]⟩
  , ⟨"Fused.begin",
      ["method-receiver", "array-field-store",
       "aggregate-literal"]⟩
  , ⟨"Fused.beginArray",
      ["method-receiver", "method-call"]⟩
  , ⟨"Fused.buildList",
      ["method-receiver", "slice-range"]⟩
  , ⟨"Fused.buildDict",
      ["method-receiver", "slice-range"]⟩
  , ⟨"Fused.end",
      ["method-receiver", "method-call", "optional-pointer-capture",
       "optional-unwrap", "array-field-read", "null-store",
       "try-stmt"]⟩
  , ⟨"Fused.finishValue",
      ["method-receiver", "method-call", "optional-pointer-capture",
       "optional-unwrap", "field-store"]⟩
  , ⟨"KeyCache",
      ["aggregate-layout", "optional-array-field", "pointer-fields"]⟩
  , ⟨"Py_buffer",
      ["extern-struct-layout", "optional-pointer-fields", "extern-struct-abi"]⟩
  , ⟨"raiseFusedFailure",
      ["switch-stmt", "error-set-switch", "extern-call",
       "aggregate-layout"]⟩
  , ⟨"isSubtype",
      ["extern-struct-layout", "align-cast", "ptr-cast",
       "extern-call", "orelse-return"]⟩
  , ⟨"docView",
      ["optional-argument", "orelse-return", "extern-call",
       "std-mem-zeroes", "optional-unwrap", "ptr-cast", "align-cast",
       "int-cast", "extern-struct-layout", "extern-global-address",
       "defer", "aggregate-layout"]⟩
  , ⟨"fusedLoads",
      ["defer", "orelse-early-return", "extern-call",
       "method-call", "qualified-call", "aggregate-layout"]⟩
  , ⟨"zigolean_fused_materialize",
      ["extern-fn-decl", "extern-call", "abi-boundary"]⟩
  , ⟨"zigolean_tiny_materialize",
      ["extern-fn-decl", "extern-call", "abi-boundary"]⟩ ]

theorem builderInputWallZ0Features_cover :
    (builderInputWallZ0Features.map Prod.fst) =
      builderInputWalls.map (fun w => w.symbol) := by decide

theorem builderInputWallZ0Features_count :
    builderInputWallZ0Features.length = 40 := by decide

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
