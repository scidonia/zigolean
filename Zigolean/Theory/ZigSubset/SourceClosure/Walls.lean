/-
Exact wall manifest for the shipped encoder/parser slices. Each row names one
source form outside the Z0/JsonSurface denotation with its working-file anchor
and reason. `SourceClosure.Checks` checks every anchor in the working tree and
fails elaboration if one is absent. No wall row is a theorem assumption. The
`specialMask` and `sink.hasNoncharByte` slices are now source-encoded and
denoted (`SpecialMask.lean`, `HasNonchar.lean`), so the remaining SIMD walls
are `@reduce`, array `@splat`, and other SIMD forms outside the admitted
lane-wise vector subset.
-/
import Zigolean.Theory.ZigSubset.Semantics

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zigolean.Theory.ZigSubset.SourceClosure

/-- The kinds of source feature recorded in the wall manifest. -/
inductive WallKind
  | bitwiseOps | scalarGlobal
  | simdVector | globalTable | comptimeBlock | methodReceiver
  | pointerAddress | alignmentCast | pointerFieldWrite | floatFormat
  | stdLibrary | externBoundary | compoundAssignment | labelledBlock
  | sliceFor | intFromBool | builtinUnsupported | comptimeType
  | errorSetUnionSource | jsonSurfaceControl | jsonSurfaceErrorFlow
  | importDirective | anytypeParam | aggregateLayout | atomicAccess
deriving Repr, BEq, DecidableEq

/-- One wall row: its kind, the repository-relative source file, an exact
anchor text occurring in that file, the disposition status, and the reason. -/
structure WallRow where
  kind : WallKind
  source : String
  lineAnchor : String
  status : String
  reason : String
deriving Repr, DecidableEq

/-- The exact wall/extension-disposition manifest for the remaining source
forms outside the Z0 source encoding and denotation.

G1 (unsigned bitwise in `Options.fromBits`) and G2 (scalar `u64` globals) are
no longer wall rows: `Encoded.lean` parses the pinned source slices, encodes
them into Z0 `Program`s, and proves their denotation. Z0 also admits `f64`
scalar globals as 64-bit patterns (witnessed), but no shipped f64 literal or
global initializer is source-encoded and f64 arithmetic/formatting remains
unsupported. G3's `token_end`, `hex_nibble`, and `escape_table` table data are
modeled as source-pinned data (`Program.tables`), while all three `blk:`
initializers are still not executed, so the three G3 rows remain as
comptime-block walls. The shipped `Hex4`/`hex4At` slice is now
source-encoded and denoted (`Hex4.lean`), so its `@as(*align(1) const u32,
@ptrCast(p)).*` load is no longer a wall row. -/
def wallRows : List WallRow :=
  [ -- G3: aggregate/table global data is modeled, but its comptime block
    -- initializer is not executed or source-encoded.
    { kind := .comptimeBlock
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "const token_end: [256]bool = blk: {"
      status := "wall"
      reason := "table global data is modeled and source-pinned; the blk/@splat/for initializer is not executed by Z0" },
    { kind := .comptimeBlock
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "const hex_nibble: [256]u8 = blk: {"
      status := "wall"
      reason := "table global data is modeled and source-pinned; the blk/@splat/while/switch initializer is not executed by Z0" },
    { kind := .comptimeBlock
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "const escape_table: [256][8]u8 = blk: {"
      status := "wall"
      reason := "table global data is modeled and source-pinned; the comptime block initializer is not source-encoded or executed" },
    -- G4: method receivers; scalar pointer-field writes are modeled, so the
    -- remaining pointer-field row is blocked by the other forms in
    -- materializeInner, not by the field write itself.
    { kind := .methodReceiver
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "self.ensure(max_short_float);"
      status := "wall"
      reason := "method-call receiver resolution is not modeled" },
    { kind := .methodReceiver
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "owner.grow(owner.ctx, self.heap, self.len, new_cap) orelse"
      status := "wall"
      reason := "function-pointer owner method call is not modeled" },
    { kind := .pointerFieldWrite
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "out.status = sink.status_ok;"
      status := "wall"
      reason := "the scalar pointer-field write form is encoded, but materializeInner also uses optionals, error unions, catch, switch, defer, and extern calls that are not modeled" },
    -- G5: remaining SIMD forms: @reduce, array @splat, @ctz.
    { kind := .simdVector
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "@reduce(.Or, hv)"
      status := "wall"
      reason := "@reduce is not modeled" },
    { kind := .simdVector
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "var t: [256]bool = @splat(false);"
      status := "wall"
      reason := "array @splat initialization is not modeled (Z0 admits vector @splat only)" },
    -- G6: float arithmetic, formatting, and tables.
    { kind := .floatFormat
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "std.fmt.float.render(&sci_buf, value, .{ .mode = .scientific }) catch"
      status := "wall"
      reason := "float arithmetic, comparison, and std.fmt formatting are not modeled" },
    { kind := .floatFormat
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "const exp = std.fmt.parseInt(i32, sci[e_pos + 1 ..], 10) catch return error.NoMemory;"
      status := "wall"
      reason := "float text parsing and formatting are not modeled" },
    { kind := .floatFormat
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "const pow10 = [_]f64{"
      status := "wall"
      reason := "f64 array literal and float lookup tables are not modeled" },
    { kind := .floatFormat
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "@floatFromInt(m)"
      status := "wall"
      reason := "float/integer conversion builtins are not modeled" },
    -- G7: std.* library semantics and module imports.
    { kind := .stdLibrary
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "std.mem.order(u8, body, limit) != .gt;"
      status := "wall"
      reason := "std.mem semantics are not modeled" },
    { kind := .stdLibrary
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "std.math.maxInt(u64)"
      status := "wall"
      reason := "std.math semantics are not modeled" },
    -- G8: pointer/alignment/address forms.
    { kind := .pointerAddress
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "@intFromPtr(p) - @intFromPtr(p_in) + len;"
      status := "wall"
      reason := "pointer-to-integer address arithmetic is not modeled" },
    { kind := .alignmentCast
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "@as(*align(1) u64, @ptrCast(self.p)).* = word;"
      status := "wall"
      reason := "aligned pointer cast and load/store semantics are not modeled" },
    { kind := .alignmentCast
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "const p: [*]u32 = @ptrCast(@alignCast(bytes.ptr));"
      status := "wall"
      reason := "@alignCast pointer alignment coercion is not modeled" },
    -- G9: compound assignment, labelled blocks, slice for, while/switch
    -- control flow.
    { kind := .compoundAssignment
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "self.len += len;"
      status := "wall"
      reason := "compound assignment to a pointer field is not modeled" },
    { kind := .compoundAssignment
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "self.i += 1;"
      status := "wall"
      reason := "compound assignment to a pointer field is not modeled" },
    { kind := .labelledBlock
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "break :blk t;"
      status := "wall"
      reason := "labelled block break is not modeled" },
    { kind := .sliceFor
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "for (sci[i..e_pos]) |ch| {"
      status := "wall"
      reason := "slice for-loop is not modeled" },
    -- G10: source-level error-set union declaration flattening; Z0 core
    -- already expresses finite error sets with explicit flattening.
    { kind := .errorSetUnionSource
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "const ScanError = Fail || error{Refused};"
      status := "extension-surface-not-denoted"
      reason := "finite error sets are expressible in Z0 with explicit error-set flattening; source error-set union declaration elaboration is not denoted" },
    { kind := .errorSetUnionSource
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "pub const EncodeError = error{"
      status := "extension-surface-not-denoted"
      reason := "error-set declaration source elaboration is not denoted; Z0 represents finite sets directly" },
    -- G9: control flow admitted by Z0 core but rejected by JsonSurface DenoteExt.
    { kind := .jsonSurfaceControl
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "switch (c) {"
      status := "extension-surface-not-denoted"
      reason := "Z0 core admits switch with integer-range patterns; JsonSurface DenoteExt rejects switch and the shortUtf8 source slice is not encoded" },
    { kind := .jsonSurfaceControl
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "while (i < n)"
      status := "extension-surface-not-denoted"
      reason := "Z0 core admits while with continue expressions; JsonSurface DenoteExt rejects while and the shortUtf8 source slice is not encoded" },
    { kind := .jsonSurfaceControl
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "continue;"
      status := "extension-surface-not-denoted"
      reason := "Z0 core admits continue; JsonSurface DenoteExt rejects continue and the shortUtf8 source slice is not encoded" },
    -- G10: error unions, optionals, try and defer admitted by Z0 core but rejected by JsonSurface DenoteExt.
    { kind := .jsonSurfaceErrorFlow
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "Fail!bool"
      status := "extension-surface-not-denoted"
      reason := "Z0 core represents finite error sets and error unions; JsonSurface DenoteExt rejects error unions and the validUtf8 source slice is not encoded" },
    { kind := .jsonSurfaceErrorFlow
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "?*PyObject"
      status := "extension-surface-not-denoted"
      reason := "Z0 core represents optional values; JsonSurface DenoteExt rejects optionals and the materialize source slice is not encoded" },
    { kind := .jsonSurfaceErrorFlow
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "try self.ensure(1);"
      status := "extension-surface-not-denoted"
      reason := "Z0 core admits try; JsonSurface DenoteExt rejects try and the Buffer.appendByte source slice is not encoded" },
    { kind := .jsonSurfaceErrorFlow
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "defer if (heap) |p| free(p);"
      status := "extension-surface-not-denoted"
      reason := "Z0 core admits defer; JsonSurface DenoteExt rejects defer and the validUtf8 source slice is not encoded" },
    { kind := .jsonSurfaceErrorFlow
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "errdefer snk.stack_len = count;"
      status := "extension-surface-not-denoted"
      reason := "Z0 core admits errdefer; JsonSurface rejects errdefer and the fused parseLiteralRun source slice is not encoded" },
    { kind := .jsonSurfaceErrorFlow
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "parser.run() catch |e| switch (e) {"
      status := "extension-surface-not-denoted"
      reason := "Z0 core admits catch and switch on error values; JsonSurface DenoteExt rejects catch and the fused entry source slice is not encoded" },
    { kind := .jsonSurfaceErrorFlow
      source := "python/src/zigolean_sink.zig"
      lineAnchor := "c.sink.key(quote, close) catch |e| return sinkFail(c, e);"
      status := "extension-surface-not-denoted"
      reason := "Z0 core admits catch on error unions; JsonSurface DenoteExt rejects catch and the sink object/array loop source slices are not encoded" },
    { kind := .jsonSurfaceErrorFlow
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "const obj: ?*PyObject = built catch null;"
      status := "extension-surface-not-denoted"
      reason := "Z0 core admits catch with nullable fallback; JsonSurface rejects optionals/catch and the fused valueAtToken source slice is not encoded" },
    { kind := .jsonSurfaceErrorFlow
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "return self.heap orelse @as([*]u8, @ptrCast(&self.storage));"
      status := "extension-surface-not-denoted"
      reason := "Z0 core admits orelse on optionals; JsonSurface DenoteExt rejects orelse and the Buffer.base source slice is not encoded" },
    { kind := .jsonSurfaceErrorFlow
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "if (heap) |p|"
      status := "extension-surface-not-denoted"
      reason := "Z0 core admits optional payload capture; JsonSurface rejects optional capture and the fused validUtf8 cleanup source slice is not encoded" },
    { kind := .jsonSurfaceControl
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "inline for (0..ln) |e| {"
      status := "extension-surface-not-denoted"
      reason := "Z0 core admits inlineFor over ranges; JsonSurface rejects inline for and the fused literalAt source slice is not encoded" },
    -- G11: extern/CPython boundaries.
    { kind := .externBoundary
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "extern fn leanllvm_json_utf8(b: [*]const u8, n: u64, ungated: c_int) u64;"
      status := "wall"
      reason := "extern/CPython boundary semantics are not modeled" },
    { kind := .externBoundary
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "extern fn malloc(n: usize) ?*anyopaque;"
      status := "wall"
      reason := "allocator/extern boundary semantics are not modeled" },
    { kind := .externBoundary
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "extern fn zigolean_tiny_materialize(doc: [*]const u8, n: u64) ?*PyObject;"
      status := "wall"
      reason := "CPython object-boundary semantics are not modeled" },
    -- G12: missing builtins and unsupported forms.
    { kind := .intFromBool
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "@intFromBool(key)"
      status := "wall"
      reason := "@intFromBool is not modeled (not needed by the currently encoded predicate and options targets)" },
    { kind := .builtinUnsupported
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "return .{ .x = x, .len = @intCast(@ctz(h) >> 3) };"
      status := "wall"
      reason := "@ctz is not modeled" },
    { kind := .builtinUnsupported
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "@memset(raw[0..before], 0);"
      status := "wall"
      reason := "@memset executable semantics are not modeled" },
    { kind := .builtinUnsupported
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "@memcpy(raw[before .. before + len], doc[0..len]);"
      status := "wall"
      reason := "@memcpy executable semantics are not modeled" },
    { kind := .builtinUnsupported
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "const log2v: u32 = 63 - @clz(v | 1);"
      status := "wall"
      reason := "@clz is not modeled" },
    { kind := .builtinUnsupported
      source := "python/src/zigolean_dumps.zig"
      lineAnchor := "@memset(self.p[0..chunk], ' ');"
      status := "wall"
      reason := "@memset executable semantics are not modeled" },
    -- G11/G12: module, ABI, type-generic, layout and synchronization walls.
    { kind := .importDirective
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "const std = @import(\"std\");"
      status := "wall"
      reason := "@import and cross-file module resolution are not modeled" },
    { kind := .externBoundary
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "callconv(.c)"
      status := "wall"
      reason := "the C calling convention and exported ABI boundary are outside both denotations" },
    { kind := .externBoundary
      source := "python/src/zigolean_fused_ext.zig"
      lineAnchor := "@export(&materialize, .{"
      status := "wall"
      reason := "@export wiring and the exported symbol boundary are not modeled" },
    { kind := .anytypeParam
      source := "python/src/zigolean_sink.zig"
      lineAnchor := "inline fn sinkFail(c: anytype, e: Fail) c_int {"
      status := "wall"
      reason := "anytype parameters are not modeled" },
    { kind := .comptimeType
      source := "python/src/zigolean_sink.zig"
      lineAnchor := "fn Ctx(comptime S: type) type {"
      status := "wall"
      reason := "comptime type parameters and type-returning containers are not modeled" },
    { kind := .aggregateLayout
      source := "python/src/zigolean_dom.zig"
      lineAnchor := "pub const PyObject = extern struct {"
      status := "wall"
      reason := "CPython extern struct layout declarations are not derived from source; Z0 supplies aggregate layout only through a LayoutTable for comptime checks" },
    { kind := .externBoundary
      source := "python/src/zigolean_dom.zig"
      lineAnchor := "extern fn PyUnicode_New(size: isize, maxchar: u32) ?*PyObject;"
      status := "wall"
      reason := "CPython DOM extern-function boundary semantics are not modeled" },
    { kind := .aggregateLayout
      source := "python/src/zigolean_sink.zig"
      lineAnchor := "const S1Carry = extern struct {"
      status := "wall"
      reason := "extern struct C layout is not derived; Z0 supplies aggregate layout only through a LayoutTable for comptime checks" },
    { kind := .aggregateLayout
      source := "python/src/zigolean_sink.zig"
      lineAnchor := "if (@sizeOf(S1Carry) != 24) @compileError(\"s1_carry layout\");"
      status := "wall"
      reason := "@sizeOf aggregate layout assertions are not verified from source declarations; only supplied LayoutTable facts are checked" },
    { kind := .aggregateLayout
      source := "python/src/zigolean_sink.zig"
      lineAnchor := "if (@offsetOf(LoadsError, \"offset\") != 8) @compileError(\"loads_error offset\");"
      status := "wall"
      reason := "@offsetOf aggregate field offsets are not derived from source declarations; only supplied LayoutTable facts are checked" },
    { kind := .atomicAccess
      source := "python/src/zigolean_sink.zig"
      lineAnchor := "if (!@atomicLoad(bool, &entry_table_ready, .acquire)) {"
      status := "wall"
      reason := "atomics and volatile synchronization are not modeled" } ]

/-- Unsupported forms still recorded outside the wall anchors: f64 arithmetic,
comparison and formatting; signed bitwise and division/remainder; SIMD forms
beyond the admitted lane-wise vector subset (including indexed vector-pointer
loads and vector stores), std.*, externs,
pointer/aggregate layouts, atomics, and computed table initializers. -/
def remainingUnsupported : List String :=
  [ "f64 arithmetic, comparison, formatting and f64 literal initializers (f64 scalar globals are admitted as bit patterns)",
    "signed bitwise operators, division/remainder, and arithmetic forms outside the admitted unsigned arithmetic and scalar-pointer addition subset",
    "SIMD forms beyond the admitted lane-wise vector subset (indexed vector-pointer loads, vector memory stores, @reduce, vector arithmetic, and bitCast other than boolean-vector to same-width unsigned integer), array @splat, @ctz/@clz, @intFromBool, @memcpy/@memset",
    "std.* library semantics, @import/@export, variadic externs and C calling conventions",
    "method receivers, pointer-field writes of aggregate fields containing aggregates or non-core field layouts, labelled blocks, slice for-loops and runtime aggregate layout",
    "atomics/volatile access, anytype/comptime type generics, and computed table initializers" ]

/-- The wall manifest is non-empty. -/
theorem wallRows_nonempty : wallRows.length > 0 := by
  decide

/-- The wall manifest has 57 rows after the G1/G2 closures and the encoded
`hex4At` and `specialMask` source slices. -/
theorem wallRows_length : wallRows.length = 57 := by
  decide

theorem remainingUnsupported_nonempty : remainingUnsupported.length > 0 := by
  decide

end Zigolean.Theory.ZigSubset.SourceClosure
