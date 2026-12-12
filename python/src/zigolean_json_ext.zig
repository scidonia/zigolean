// zigolean_json_ext.zig -- `_zigolean_json`, the CPython extension.
//
// One call parses a complete JSON document with the pinned Zig staging pass
// and walk (`leanllvm_json_tape_flat_zig`) and folds the packed tape into
// ordinary Python values.  The parser owns its scratch and the record buffer;
// CPython owns every returned object.  The C API is declared rather than
// imported so the build needs no Python headers; the shared PyObject type and
// the direct builder's declarations live in `zigolean_dom.zig`, and all of them
// are the version-specific public ABI for CPython 3.12 on x86-64 Linux.
//
// Value and error policy is frozen in `__init__.py` and the package README.

const std = @import("std");
const dom = @import("zigolean_dom.zig");
const sink = @import("zigolean_sink.zig");
const json_encode = @import("zigolean_dumps.zig");

// ---------------------------------------------------------------------------
// CPython 3.12 public C API (version-specific, no Py_LIMITED_API).
// ---------------------------------------------------------------------------

const PyObject = dom.PyObject;

const PyCFunction = *const fn (?*PyObject, ?*PyObject) callconv(.c) ?*PyObject;

const PyMethodDef = extern struct {
    ml_name: ?[*:0]const u8,
    ml_meth: ?PyCFunction,
    ml_flags: c_int,
    ml_doc: ?[*:0]const u8,
};

const PyModuleDef_Base = extern struct {
    ob_base: PyObject,
    m_init: ?*anyopaque,
    m_index: isize,
    m_copy: ?*PyObject,
};

const PyModuleDef = extern struct {
    m_base: PyModuleDef_Base,
    m_name: ?[*:0]const u8,
    m_doc: ?[*:0]const u8,
    m_size: isize,
    m_methods: ?[*]PyMethodDef,
    m_slots: ?*anyopaque,
    m_traverse: ?*anyopaque,
    m_clear: ?*anyopaque,
    m_free: ?*anyopaque,
};

const METH_VARARGS: c_int = 0x0001;
const METH_KEYWORDS: c_int = 0x0002;
const METH_FASTCALL: c_int = 0x0080;
const PYTHON_API_VERSION: c_int = 1013;

/// The version-specific `Py_buffer` layout for CPython 3.12 on x86-64.  The
/// extension only reads `buf` and `len`; the remaining fields are the
/// exporter's and `PyBuffer_Release` reads them back.
const Py_buffer = extern struct {
    buf: ?*anyopaque,
    obj: ?*PyObject,
    len: isize,
    itemsize: isize,
    readonly: c_int,
    ndim: c_int,
    format: ?[*:0]u8,
    shape: ?[*]isize,
    strides: ?[*]isize,
    suboffsets: ?[*]isize,
    internal: ?*anyopaque,
};

comptime {
    if (@sizeOf(Py_buffer) != 80) @compileError("Py_buffer layout");
}

/// A type object is only ever used by address (`PyType_IsSubtype`); its
/// fields are never read, so the prefix layout is enough.
const PyTypeObject = extern struct {
    ob_refcnt: isize,
    ob_type: ?*anyopaque,
};

/// A type object's prefix when its `tp_name` is read: `PyVarObject` then the
/// name pointer, which the encoder's refusal messages print.
const PyVarObject = extern struct {
    ob_refcnt: isize,
    ob_type: ?*anyopaque,
    ob_size: isize,
};

const PyTypeNamePrefix = extern struct {
    ob_base: PyVarObject,
    tp_name: [*:0]const u8,
};

comptime {
    if (@sizeOf(PyTypeNamePrefix) != 32) @compileError("PyTypeObject prefix layout");
    if (@offsetOf(PyTypeNamePrefix, "tp_name") != 24) @compileError("PyTypeObject tp_name offset");
}

/// `PyBUF_ND` is `PyBUF_CONTIG_RO` in CPython's flags: a C-contiguous,
/// read-only byte span, possibly with more than one dimension.  An exporter
/// refuses a non-contiguous view with `BufferError`.
const PyBUF_CONTIG_RO: c_int = 0x0008;

extern fn PyArg_ParseTuple(args: ?*PyObject, format: [*:0]const u8, ...) c_int;
extern fn PyBytes_AsString(o: ?*PyObject) ?[*]u8;
extern fn PyBytes_AsStringAndSize(o: ?*PyObject, buf: *?[*]u8, len: *isize) c_int;
extern fn PyBytes_Size(o: ?*PyObject) isize;
extern fn PyByteArray_AsString(o: ?*PyObject) ?[*]u8;
extern fn PyByteArray_Size(o: ?*PyObject) isize;
extern fn PyUnicode_AsUTF8AndSize(o: ?*PyObject, len: *isize) ?[*]const u8;
extern fn PyObject_GetBuffer(o: ?*PyObject, view: *Py_buffer, flags: c_int) c_int;
extern fn PyBuffer_Release(view: *Py_buffer) void;
extern fn PyType_IsSubtype(a: *PyTypeObject, b: *PyTypeObject) c_int;
extern fn PyErr_ExceptionMatches(t: ?*PyObject) c_int;
extern var PyBytes_Type: PyTypeObject;
extern var PyByteArray_Type: PyTypeObject;
extern var PyUnicode_Type: PyTypeObject;
extern var PyMemoryView_Type: PyTypeObject;
extern fn PyBytes_FromStringAndSize(s: ?[*]const u8, n: isize) ?*PyObject;
/// The interpreter's private in-place `bytes` resize.  It is not part of the
/// limited API, so the reference is weak: an interpreter that does not export
/// it still imports this module, `null` says so, and the writer then falls
/// back to a private span plus one final copy.
const _PyBytes_Resize = @extern(*const fn (pv: *?*PyObject, newsize: isize) callconv(.c) c_int, .{
    .name = "_PyBytes_Resize",
    .linkage = .weak,
});
extern fn Py_IncRef(o: ?*PyObject) void;
extern fn Py_DecRef(o: ?*PyObject) void;
extern fn PyList_New(n: isize) ?*PyObject;
extern fn PyList_Append(l: ?*PyObject, item: ?*PyObject) c_int;
extern fn PyDict_New() ?*PyObject;
extern fn PyDict_SetItem(d: ?*PyObject, k: ?*PyObject, v: ?*PyObject) c_int;
extern fn PyUnicode_DecodeUTF8(s: [*]const u8, n: isize, errors: [*:0]const u8) ?*PyObject;
extern fn PyUnicode_FromStringAndSize(s: [*]const u8, n: isize) ?*PyObject;
extern fn PyLong_FromString(s: [*:0]const u8, pend: ?*?[*:0]u8, base: c_int) ?*PyObject;
extern fn PyLong_FromLongLong(v: c_longlong) ?*PyObject;
extern fn PyLong_FromUnsignedLongLong(v: c_ulonglong) ?*PyObject;
extern fn PyFloat_FromDouble(d: f64) ?*PyObject;
extern fn PyOS_string_to_double(s: [*:0]const u8, endptr: ?*?[*:0]u8, overflow_exception: ?*PyObject) f64;
extern fn PyErr_NewException(name: [*:0]const u8, base: ?*PyObject, dict: ?*PyObject) ?*PyObject;
extern fn PyErr_SetString(t: ?*PyObject, msg: [*:0]const u8) void;
extern fn PyErr_NoMemory() ?*PyObject;
extern fn PyErr_Format(t: ?*PyObject, format: [*:0]const u8, ...) ?*PyObject;
extern fn PyErr_Occurred() ?*PyObject;
extern fn PyErr_Clear() void;
extern fn PyTuple_Size(o: ?*PyObject) isize;
extern fn PyTuple_GetItem(o: ?*PyObject, i: isize) ?*PyObject;
extern fn PyObject_Str(o: ?*PyObject) ?*PyObject;
extern fn PyLong_AsLongLongAndOverflow(o: ?*PyObject, overflow: *c_int) c_longlong;
extern fn PyDict_Next(d: ?*PyObject, pos: *isize, key: *?*PyObject, value: *?*PyObject) c_int;
extern fn PyDict_Copy(d: ?*PyObject) ?*PyObject;
extern var PyBool_Type: PyTypeNamePrefix;
extern var PyLong_Type: PyTypeNamePrefix;
extern var PyFloat_Type: PyTypeNamePrefix;
extern var PyList_Type: PyTypeNamePrefix;
extern var PyTuple_Type: PyTypeNamePrefix;
extern var PyDict_Type: PyTypeNamePrefix;
extern fn PyModule_Create2(def: ?*PyModuleDef, apiver: c_int) ?*PyObject;
extern fn PyModule_AddObjectRef(m: ?*PyObject, name: [*:0]const u8, o: ?*PyObject) c_int;
extern var PyExc_ValueError: ?*PyObject;
extern var PyExc_TypeError: ?*PyObject;
extern var PyExc_BufferError: ?*PyObject;
extern var _Py_NoneStruct: PyObject;
extern var _Py_TrueStruct: PyObject;
extern var _Py_FalseStruct: PyObject;
extern var PyType_Type: PyTypeNamePrefix;
extern var PyExc_AttributeError: ?*PyObject;
extern fn PyCallable_Check(o: ?*PyObject) c_int;
extern fn PyCapsule_Import(name: [*:0]const u8, no_block: c_int) ?*anyopaque;
extern fn PyImport_ImportModule(name: [*:0]const u8) ?*PyObject;
extern fn PyType_GetDict(t: *PyTypeObject) ?*PyObject;
extern fn PyDict_GetItemString(d: ?*PyObject, key: [*:0]const u8) ?*PyObject;
extern fn PyObject_GetAttr(o: ?*PyObject, name: ?*PyObject) ?*PyObject;
extern fn PyObject_GetAttrString(o: ?*PyObject, name: [*:0]const u8) ?*PyObject;
extern fn PyObject_CallMethod(o: ?*PyObject, name: [*:0]const u8, format: [*:0]const u8, ...) ?*PyObject;
extern fn PyObject_Vectorcall(
    callable: ?*PyObject,
    args: [*]const ?*PyObject,
    nargsf: usize,
    kwnames: ?*PyObject,
) ?*PyObject;

// ---------------------------------------------------------------------------
// The producer: the pinned staging pass and walk, as exported by the Zig
// sources in `Zigolean/ReleaseFast/Export` and `json-surface/checks/.../zig`.
// ---------------------------------------------------------------------------

const TapeOutcome = extern struct {
    status: u64,
    reason: u64,
    found: u64,
    lit: u64,
    offset: u64,
    count: u64,
};

extern fn leanllvm_json_tape_flat_zig(
    data: [*]const u8,
    n: u64,
    max_input: u64,
    max_depth: u64,
    max_tokens: u64,
    rec: ?[*]u64,
    cap: u64,
    out: *TapeOutcome,
) callconv(.c) u64;

extern fn malloc(n: usize) ?*anyopaque;
extern fn free(p: ?*anyopaque) void;

const CLOCK_MONOTONIC: c_int = 1;
const Timespec = extern struct {
    sec: i64,
    nsec: i64,
};

extern fn clock_gettime(clock_id: c_int, tp: *Timespec) c_int;

fn monotonicNanos() i128 {
    var ts = Timespec{ .sec = 0, .nsec = 0 };
    _ = clock_gettime(CLOCK_MONOTONIC, &ts);
    return @as(i128, ts.sec) * 1_000_000_000 + @as(i128, ts.nsec);
}

/// The producer's representational bounds: a record names its span in 30-bit
/// fields, so a document may not exceed that span, and one token consumes at
/// least one byte, so `n` bytes bound the token count too.  The nesting limit
/// is the decoder's own.
const max_input: u64 = sink.max_input;
const max_depth: u64 = sink.max_depth;
const max_tokens: u64 = sink.max_input;

const status_ok: u64 = 0;
const status_invalid: u64 = 1;
const status_input_too_long: u64 = 2;
const status_depth_exceeded: u64 = 3;
const status_out_of_capacity: u64 = 4;
const status_no_memory: u64 = 5;

/// Record tags, `Token.tag` in `ParseNative.lean`.
const tag_open_bracket: u64 = 0;
const tag_close_bracket: u64 = 1;
const tag_open_brace: u64 = 2;
const tag_close_brace: u64 = 3;
const tag_comma: u64 = 4;
const tag_colon: u64 = 5;
const tag_null: u64 = 6;
const tag_true: u64 = 7;
const tag_false: u64 = 8;
const tag_number: u64 = 9;
const tag_string: u64 = 10;

const span_mask: u64 = 0x3FFFFFFF;

var decode_error: ?*PyObject = null;

// ---------------------------------------------------------------------------
// Parsing.
// ---------------------------------------------------------------------------

const ParseResult = struct {
    status: u64,
    reason: u64,
    offset: u64,
    count: u64,
    recs: ?[*]u64,
};

/// Run the producer over `doc[0..n)`.  On success the caller owns `recs`.
/// An over-limit document is refused before any record buffer is allocated.
fn parseTape(doc: [*]const u8, n: u64) ParseResult {
    if (n > max_input) {
        return .{ .status = status_input_too_long, .reason = 0, .offset = n, .count = 0, .recs = null };
    }
    // One record cannot exceed one input byte, so `n` records always suffice;
    // an empty input still needs a defined pointer for the producer's ABI.
    const bytes: usize = if (n == 0) 8 else @intCast(n * 8);
    const raw = malloc(bytes) orelse
        return .{ .status = status_no_memory, .reason = 0, .offset = 0, .count = 0, .recs = null };
    const recs: [*]u64 = @ptrCast(@alignCast(raw));
    var out = TapeOutcome{ .status = 0, .reason = 0, .found = 0, .lit = 0, .offset = 0, .count = 0 };
    _ = leanllvm_json_tape_flat_zig(doc, n, max_input, max_depth, max_tokens, recs, n, &out);
    if (out.status != status_ok) {
        free(raw);
        return .{ .status = out.status, .reason = out.reason, .offset = out.offset, .count = 0, .recs = null };
    }
    return .{ .status = status_ok, .reason = 0, .offset = 0, .count = out.count, .recs = recs };
}

fn reasonName(reason: u64) [*:0]const u8 {
    return switch (reason) {
        1 => "unexpected_end",
        2 => "unexpected_byte",
        3 => "bad_literal",
        4 => "bad_number",
        5 => "unterminated_string",
        6 => "bad_escape",
        7 => "bad_utf8",
        8 => "unpaired_surrogate",
        9 => "noncharacter",
        10 => "control_character",
        11 => "expected_colon",
        12 => "expected_comma",
        13 => "expected_close_bracket",
        14 => "expected_close_brace",
        15 => "trailing_data",
        16 => "byte_order_mark",
        else => "invalid_json",
    };
}

fn raiseNamed(name: [*:0]const u8, offset: u64) void {
    var buf: [96]u8 = undefined;
    const msg = std.fmt.bufPrintSentinel(&buf, "{s} at byte {d}", .{ name, offset }, 0) catch "invalid json";
    PyErr_SetString(decode_error, msg.ptr);
}

fn raiseParseFailure(out: ParseResult) void {
    switch (out.status) {
        status_invalid => raiseNamed(reasonName(out.reason), out.offset),
        status_input_too_long => raiseNamed("input_too_long", out.offset),
        status_depth_exceeded => raiseNamed("depth_exceeded", out.offset),
        status_out_of_capacity => raiseNamed("out_of_capacity", out.offset),
        status_no_memory => _ = PyErr_NoMemory(),
        else => raiseNamed("internal_status", out.offset),
    }
}

// ---------------------------------------------------------------------------
// Scratch: one growable buffer per materialisation, for unescaped string
// bodies and NUL-terminated number spans.
// ---------------------------------------------------------------------------

const Scratch = struct {
    ptr: ?[*]u8 = null,
    cap: usize = 0,

    fn ensure(self: *Scratch, len: usize) Fail![]u8 {
        if (len > self.cap) {
            var new_cap: usize = if (self.cap == 0) 256 else self.cap;
            while (new_cap < len) new_cap *= 2;
            const p = malloc(new_cap) orelse return error.NoMemory;
            if (self.ptr) |old| free(old);
            self.ptr = @ptrCast(p);
            self.cap = new_cap;
        }
        return self.ptr.?[0..len];
    }

    fn deinit(self: *Scratch) void {
        if (self.ptr) |p| free(p);
        self.ptr = null;
        self.cap = 0;
    }
};

const Fail = dom.Fail;

// ---------------------------------------------------------------------------
// String bodies.  The producer has already validated the body: escapes are
// complete, UTF-8 is valid, surrogates are paired, and no raw character is
// a control character or a noncharacter.  The fold does not re-validate that
// domain on the hot path; it checks the structural span shape (both quotes,
// in bounds) and reports a mismatch as `BadTape`.
// ---------------------------------------------------------------------------

fn hex4(p: [*]const u8) ?u32 {
    var v: u32 = 0;
    var i: usize = 0;
    while (i < 4) : (i += 1) {
        const c = p[i];
        const d: u32 = switch (c) {
            '0'...'9' => c - '0',
            'a'...'f' => c - 'a' + 10,
            'A'...'F' => c - 'A' + 10,
            else => return null,
        };
        v = (v << 4) | d;
    }
    return v;
}

fn encodeUtf8(cp: u32, out: []u8) usize {
    if (cp < 0x80) {
        out[0] = @intCast(cp);
        return 1;
    }
    if (cp < 0x800) {
        out[0] = @intCast(0xC0 | (cp >> 6));
        out[1] = @intCast(0x80 | (cp & 0x3F));
        return 2;
    }
    if (cp < 0x10000) {
        out[0] = @intCast(0xE0 | (cp >> 12));
        out[1] = @intCast(0x80 | ((cp >> 6) & 0x3F));
        out[2] = @intCast(0x80 | (cp & 0x3F));
        return 3;
    }
    out[0] = @intCast(0xF0 | (cp >> 18));
    out[1] = @intCast(0x80 | ((cp >> 12) & 0x3F));
    out[2] = @intCast(0x80 | ((cp >> 6) & 0x3F));
    out[3] = @intCast(0x80 | (cp & 0x3F));
    return 4;
}

/// Decode one quoted string record.  `stop - start` includes both quotes.
fn decodeString(doc: [*]const u8, n: u64, start: u64, stop: u64, scratch: *Scratch) Fail!*PyObject {
    // A string record's span carries both quotes; a span that does not is a
    // tape the producer did not write.
    if (stop > n or start + 2 > stop) return error.BadTape;
    if (doc[start] != '"' or doc[stop - 1] != '"') return error.BadTape;
    const body = doc + start + 1;
    const len: usize = @intCast(stop - start - 2);

    var has_escape = false;
    var i: usize = 0;
    while (i < len) : (i += 1) {
        if (body[i] == '\\') {
            has_escape = true;
            break;
        }
    }
    if (!has_escape) {
        // The document is validated UTF-8; this cannot fail on that ground.
        return PyUnicode_DecodeUTF8(body, @intCast(len), "strict") orelse error.PyError;
    }

    const out = try scratch.ensure(len);
    var o: usize = 0;
    var j: usize = 0;
    while (j < len) {
        const ch = body[j];
        if (ch != '\\') {
            out[o] = ch;
            o += 1;
            j += 1;
            continue;
        }
        j += 1;
        if (j >= len) return error.BadTape;
        switch (body[j]) {
            '"' => {
                out[o] = '"';
                o += 1;
                j += 1;
            },
            '\\' => {
                out[o] = '\\';
                o += 1;
                j += 1;
            },
            '/' => {
                out[o] = '/';
                o += 1;
                j += 1;
            },
            'b' => {
                out[o] = 0x08;
                o += 1;
                j += 1;
            },
            'f' => {
                out[o] = 0x0C;
                o += 1;
                j += 1;
            },
            'n' => {
                out[o] = '\n';
                o += 1;
                j += 1;
            },
            'r' => {
                out[o] = '\r';
                o += 1;
                j += 1;
            },
            't' => {
                out[o] = '\t';
                o += 1;
                j += 1;
            },
            'u' => {
                if (j + 4 >= len) return error.BadTape;
                var cp = hex4(body + j + 1) orelse return error.BadTape;
                j += 5;
                if (cp >= 0xD800 and cp <= 0xDBFF) {
                    if (j + 5 >= len or body[j] != '\\' or body[j + 1] != 'u') return error.BadTape;
                    const lo = hex4(body + j + 2) orelse return error.BadTape;
                    if (lo < 0xDC00 or lo > 0xDFFF) return error.BadTape;
                    cp = 0x10000 + ((cp - 0xD800) << 10) + (lo - 0xDC00);
                    j += 6;
                } else if (cp >= 0xDC00 and cp <= 0xDFFF) {
                    return error.BadTape;
                }
                o += encodeUtf8(cp, out[o..]);
            },
            else => return error.BadTape,
        }
    }
    return PyUnicode_DecodeUTF8(out.ptr, @intCast(o), "strict") orelse error.PyError;
}

/// Parse a JSON integer span directly into a CPython int when it fits `u64`
/// or a signed `i64`. The lexical filter in `decodeNumber` has already
/// excluded non-number characters; this only handles the decimal digits and
/// one leading minus. Overflow falls back to `PyLong_FromString`.
fn fastInteger(p: [*]const u8, len: usize) ?*PyObject {
    if (len == 0) return null;
    var i: usize = 0;
    var neg = false;
    if (p[0] == '-') {
        neg = true;
        i = 1;
        if (i == len) return null;
    }
    var mag: u64 = 0;
    while (i < len) : (i += 1) {
        const ch = p[i];
        if (ch < '0' or ch > '9') return null;
        const d: u64 = @intCast(ch - '0');
        if (mag > (std.math.maxInt(u64) - d) / 10) return null;
        mag = mag * 10 + d;
    }
    if (neg) {
        if (mag > (@as(u64, 1) << 63)) return null;
        if (mag == (@as(u64, 1) << 63)) {
            return PyLong_FromLongLong(std.math.minInt(i64)) orelse null;
        }
        return PyLong_FromLongLong(-@as(i64, @intCast(mag))) orelse null;
    }
    return PyLong_FromUnsignedLongLong(mag) orelse null;
}

fn decodeNumber(doc: [*]const u8, n: u64, start: u64, stop: u64, scratch: *Scratch) Fail!*PyObject {
    if (stop > n or start >= stop) return error.BadTape;
    const p = doc + start;
    const len: usize = @intCast(stop - start);
    // `PyLong_FromString` accepts surrounding whitespace and underscores, so
    // the span is restricted to the characters a JSON number token can hold
    // before the conversion.  This is a lexical filter, not the number
    // grammar; the producer validated the grammar.
    if (p[0] != '-' and (p[0] < '0' or p[0] > '9')) return error.BadTape;
    for (p[0..len]) |ch| {
        switch (ch) {
            '0'...'9', '-', '+', '.', 'e', 'E' => {},
            else => return error.BadTape,
        }
    }
    var is_float = false;
    for (p[0..len]) |ch| {
        if (ch == '.' or ch == 'e' or ch == 'E') {
            is_float = true;
            break;
        }
    }
    if (!is_float) {
        if (fastInteger(p, len)) |v| return v;
    }
    const buf = try scratch.ensure(len + 1);
    @memcpy(buf[0..len], p[0..len]);
    buf[len] = 0;
    const z: [*:0]const u8 = @ptrCast(buf.ptr);
    if (!is_float) {
        // The tape's number span is the producer's validated JSON number.
        return PyLong_FromString(z, null, 10) orelse error.PyError;
    }
    const d = PyOS_string_to_double(z, null, null);
    if (PyErr_Occurred() != null) return error.PyError;
    return PyFloat_FromDouble(d) orelse error.PyError;
}

const FrameKind = enum { array, object };
const FrameState = enum {
    array_first,
    array_value,
    array_after,
    object_first,
    object_key,
    colon,
    object_value,
    object_after,
};

const Frame = struct {
    kind: FrameKind,
    state: FrameState,
    obj: ?*PyObject,
    key: ?*PyObject,
};

/// The producer refuses a container beyond the nesting limit, so a tape that
/// opens more is a tape the producer did not write.  The frame array must be
/// at least as deep as the producer's limit.
const max_frames: usize = sink.max_depth;

comptime {
    if (dom.max_frames < sink.max_depth)
        @compileError("DOM frame capacity is below the nesting limit");
}

fn attach(f: *Frame, val: *PyObject) Fail!void {
    switch (f.kind) {
        .array => {
            if (PyList_Append(f.obj, val) != 0) return error.PyError;
        },
        .object => {
            if (f.key == null) return error.BadTape;
            if (PyDict_SetItem(f.obj, f.key, val) != 0) return error.PyError;
            Py_DecRef(f.key);
            f.key = null;
        },
    }
    Py_DecRef(val);
    f.state = switch (f.kind) {
        .array => .array_after,
        .object => .object_after,
    };
}

/// Consume one value record.  A container record pushes its frame and returns
/// null; a scalar record returns one owned reference.
fn consumeValue(
    doc: [*]const u8,
    n: u64,
    recs: [*]align(1) const u64,
    i: *usize,
    frames: *[max_frames]Frame,
    depth: *usize,
    scratch: *Scratch,
) Fail!?*PyObject {
    const w = recs[i.*];
    const kind = w & 0xF;
    const start = (w >> 4) & span_mask;
    const stop = (w >> 34) & span_mask;
    switch (kind) {
        tag_open_bracket => {
            if (depth.* == max_frames) return error.BadTape;
            const l = PyList_New(0) orelse return error.PyError;
            frames[depth.*] = .{ .kind = .array, .state = .array_first, .obj = l, .key = null };
            depth.* += 1;
            i.* += 1;
            return null;
        },
        tag_open_brace => {
            if (depth.* == max_frames) return error.BadTape;
            const d = PyDict_New() orelse return error.PyError;
            frames[depth.*] = .{ .kind = .object, .state = .object_first, .obj = d, .key = null };
            depth.* += 1;
            i.* += 1;
            return null;
        },
        tag_string => {
            const s = try decodeString(doc, n, start, stop, scratch);
            i.* += 1;
            return s;
        },
        tag_number => {
            const x = try decodeNumber(doc, n, start, stop, scratch);
            i.* += 1;
            return x;
        },
        tag_null, tag_true, tag_false => {
            const v = try singleton(kind);
            i.* += 1;
            return v;
        },
        else => return error.BadTape,
    }
}

/// Fold a producer tape into Python values.  On success the returned reference
/// is owned by the caller.  The document bytes are never copied: every string
/// and number is built from the spans it holds.  The container states follow
/// the producer's token stream exactly, so a tape with a trailing comma or a
/// close token in a value position is refused rather than silently accepted.
fn materialize(doc: [*]const u8, n: u64, recs: [*]align(1) const u64, count: usize) Fail!?*PyObject {
    var frames: [max_frames]Frame = undefined;
    var depth: usize = 0;
    var root: ?*PyObject = null;
    var owned: ?*PyObject = null;
    var scratch = Scratch{};

    errdefer {
        if (owned) |o| Py_DecRef(o);
        if (root) |o| Py_DecRef(o);
        for (frames[0..depth]) |f| {
            if (f.key) |k| Py_DecRef(k);
            if (f.obj) |o| Py_DecRef(o);
        }
        scratch.deinit();
    }

    var i: usize = 0;
    while (root == null) {
        if (i >= count) return error.BadTape;
        const kind = recs[i] & 0xF;

        if (depth == 0) {
            if (try consumeValue(doc, n, recs, &i, &frames, &depth, &scratch)) |v| root = v;
            continue;
        }

        const f = &frames[depth - 1];
        switch (f.state) {
            .array_first, .array_value => {
                if (kind == tag_close_bracket) {
                    if (f.state != .array_first) return error.BadTape;
                    i += 1;
                    if (try closeFrame(&frames, &depth)) |r| root = r;
                } else {
                    owned = try consumeValue(doc, n, recs, &i, &frames, &depth, &scratch);
                    if (owned) |v| {
                        try attach(f, v);
                        owned = null;
                    }
                }
            },
            .array_after => {
                switch (kind) {
                    tag_comma => {
                        i += 1;
                        f.state = .array_value;
                    },
                    tag_close_bracket => {
                        i += 1;
                        if (try closeFrame(&frames, &depth)) |r| root = r;
                    },
                    else => return error.BadTape,
                }
            },
            .object_first, .object_key => {
                switch (kind) {
                    tag_close_brace => {
                        if (f.state != .object_first) return error.BadTape;
                        i += 1;
                        if (try closeFrame(&frames, &depth)) |r| root = r;
                    },
                    tag_string => {
                        const w = recs[i];
                        f.key = try decodeString(doc, n, (w >> 4) & span_mask, (w >> 34) & span_mask, &scratch);
                        i += 1;
                        f.state = .colon;
                    },
                    else => return error.BadTape,
                }
            },
            .colon => {
                if (kind != tag_colon) return error.BadTape;
                i += 1;
                f.state = .object_value;
            },
            .object_value => {
                owned = try consumeValue(doc, n, recs, &i, &frames, &depth, &scratch);
                if (owned) |v| {
                    try attach(f, v);
                    owned = null;
                }
            },
            .object_after => {
                switch (kind) {
                    tag_comma => {
                        i += 1;
                        f.state = .object_key;
                    },
                    tag_close_brace => {
                        i += 1;
                        if (try closeFrame(&frames, &depth)) |r| root = r;
                    },
                    else => return error.BadTape,
                }
            },
        }
    }

    if (i != count) return error.BadTape;
    const result = root;
    root = null;
    scratch.deinit();
    return result;
}

fn singleton(kind: u64) Fail!*PyObject {
    const obj: *PyObject = switch (kind) {
        tag_null => &_Py_NoneStruct,
        tag_true => &_Py_TrueStruct,
        tag_false => &_Py_FalseStruct,
        else => return error.BadTape,
    };
    Py_IncRef(obj);
    return obj;
}

/// Pop the top frame.  A completed child is attached to its parent and the
/// returned reference is null; the outermost container is returned owned.
fn closeFrame(frames: *[max_frames]Frame, depth: *usize) Fail!?*PyObject {
    const d = depth.*;
    const child = frames[d - 1].obj.?;
    if (d == 1) {
        frames[0].obj = null;
        depth.* = 0;
        return child;
    }
    try attach(&frames[d - 2], child);
    depth.* = d - 1;
    return null;
}

// ---------------------------------------------------------------------------
// Python entry points.
// ---------------------------------------------------------------------------

fn raiseFail(e: Fail) void {
    switch (e) {
        error.PyError => {},
        error.NoMemory => _ = PyErr_NoMemory(),
        error.BadTape => PyErr_SetString(PyExc_ValueError, "invalid tape"),
    }
}

fn bytesArg(obj: ?*PyObject) Fail![*]const u8 {
    const p = PyBytes_AsString(obj) orelse return error.PyError;
    return p;
}

/// Turn a fused-materialisation failure into the Python exception the
/// retained entry points raise.  A `fail_py_error` already has one set.
fn raiseFusedFailure(out: *sink.Outcome) void {
    switch (out.status) {
        sink.fail_py_error => {},
        sink.fail_no_memory => _ = PyErr_NoMemory(),
        sink.fail_bad_tape => PyErr_SetString(PyExc_ValueError, "invalid tape"),
        else => raiseParseFailure(.{ .status = out.status, .reason = out.reason, .offset = out.offset, .count = 0, .recs = null }),
    }
}

/// The one sentence every refused object gets.  It names the accepted surface
/// rather than the object's own type, so the message is the same for every
/// unsupported argument.
const input_type_message = "Input must be bytes, bytearray, memoryview, or str";

/// A borrowed byte span over the caller's argument.  The view never copies:
/// `bytes`, `bytearray` and `str` expose their own bytes, and a `memoryview`
/// is read through the buffer protocol.  The argument reference keeps the
/// underlying object alive, and the GIL is held for the whole decode, so a
/// writable `bytearray` or view cannot change underneath the parser.
const DocView = struct {
    ptr: [*]const u8,
    len: usize,
    /// Present only for the buffer-protocol branch; released on every path.
    buffer: ?Py_buffer = null,

    fn deinit(self: *DocView) void {
        if (self.buffer) |*b| PyBuffer_Release(b);
    }
};

/// An empty document still needs a defined, non-null pointer for the parser's
/// ABI, so zero-length inputs share this byte.
const empty_document = [1]u8{0};

fn isSubtype(obj: *PyObject, t: *PyTypeObject) bool {
    const ty: *PyTypeObject = @ptrCast(@alignCast(obj.ob_type orelse return false));
    return PyType_IsSubtype(ty, t) != 0;
}

/// Borrow the document bytes from one argument.  On failure a Python
/// exception is already set and `null` is returned.
fn docView(obj: ?*PyObject) ?DocView {
    const o = obj orelse {
        PyErr_SetString(PyExc_TypeError, input_type_message);
        return null;
    };
    if (isSubtype(o, &PyUnicode_Type)) {
        var len: isize = 0;
        const p = PyUnicode_AsUTF8AndSize(o, &len) orelse return null;
        if (len < 0) return null;
        const n: usize = @intCast(len);
        return .{ .ptr = if (n == 0) &empty_document else p, .len = n };
    }
    if (isSubtype(o, &PyBytes_Type)) {
        var p: ?[*]u8 = null;
        var len: isize = 0;
        if (PyBytes_AsStringAndSize(o, &p, &len) != 0) return null;
        const n: usize = @intCast(len);
        return .{ .ptr = if (n == 0) &empty_document else p.?, .len = n };
    }
    if (isSubtype(o, &PyByteArray_Type)) {
        const p = PyByteArray_AsString(o) orelse return null;
        const len = PyByteArray_Size(o);
        if (len < 0) return null;
        const n: usize = @intCast(len);
        return .{ .ptr = if (n == 0) &empty_document else p, .len = n };
    }
    if (isSubtype(o, &PyMemoryView_Type)) {
        var buffer = std.mem.zeroes(Py_buffer);
        if (PyObject_GetBuffer(o, &buffer, PyBUF_CONTIG_RO) != 0) {
            // A non-contiguous view is an input-shape refusal, so it takes the
            // same class as the other refusals while keeping CPython's exact
            // sentence.  Every other exporter failure keeps its own exception.
            if (PyErr_ExceptionMatches(PyExc_BufferError) != 0) {
                PyErr_Clear();
                PyErr_SetString(PyExc_TypeError, "memoryview: underlying buffer is not C-contiguous");
            }
            return null;
        }
        const len = buffer.len;
        if (len < 0) {
            PyBuffer_Release(&buffer);
            PyErr_SetString(PyExc_ValueError, "negative buffer length");
            return null;
        }
        const n: usize = @intCast(len);
        const p: [*]const u8 = if (n == 0) &empty_document else @ptrCast(buffer.buf.?);
        return .{ .ptr = p, .len = n, .buffer = buffer };
    }
    PyErr_SetString(PyExc_TypeError, input_type_message);
    return null;
}

/// Decode the one positional argument with the fused single-pass parser,
/// which builds Python values where it recognises them instead of staging
/// positions and walking them.  Its offsets are 64-bit, so memory, not the
/// tape producer's 30-bit record span, is the only document-length bound.  A
/// short document (at most 64 bytes) is offered first to a bounded direct
/// builder, which hands anything it cannot build back to this parser.
fn fusedLoads(args: [*]const ?*PyObject) ?*PyObject {
    var view = docView(args[0]) orelse return null;
    defer view.deinit();

    var out = sink.Outcome{ .status = 0, .reason = 0, .offset = 0 };
    const value = zigolean_fused_materialize(view.ptr, @intCast(view.len), &out);
    if (value) |v| return v;
    raiseFusedFailure(&out);
    return null;
}

/// The public entry.  The argument arrives directly (`METH_FASTCALL`), so a
/// tiny document's call pays no argument-tuple allocation.  Keyword arguments
/// and an argument count other than one are refused here; the accepted
/// argument is borrowed by `docView`, which raises the fixed input
/// `TypeError` for an unsupported object.
fn pyLoads(_: ?*PyObject, args: [*]const ?*PyObject, nargs: isize, kwnames: ?*PyObject) callconv(.c) ?*PyObject {
    if (kwnames) |names| {
        if (PyTuple_Size(names) != 0) {
            PyErr_SetString(PyExc_TypeError, "loads() takes no keyword arguments");
            return null;
        }
    }
    if (nargs != 1) {
        _ = PyErr_Format(PyExc_TypeError, "function takes exactly 1 argument (%zd given)", nargs);
        return null;
    }
    return fusedLoads(args);
}

/// The measurement hook over the same fused parser.  It keeps the fixed-signature
/// calling convention it had before the public entry changed, so the two
/// entries are timed through the same path.
fn pyLoadsFused(_: ?*PyObject, args: [*]const ?*PyObject, nargs: isize) callconv(.c) ?*PyObject {
    if (nargs != 1) {
        _ = PyErr_Format(PyExc_TypeError, "function takes exactly 1 argument (%zd given)", nargs);
        return null;
    }
    return fusedLoads(args);
}

fn pyParseTape(_: ?*PyObject, args: ?*PyObject) callconv(.c) ?*PyObject {
    var data: ?*PyObject = null;
    if (PyArg_ParseTuple(args, "S", &data) == 0) return null;
    const p = bytesArg(data) catch |e| {
        raiseFail(e);
        return null;
    };
    const len = PyBytes_Size(data);
    if (len < 0) return null;
    const n: u64 = @intCast(len);

    const parsed = parseTape(p, n);
    if (parsed.status != status_ok) {
        raiseParseFailure(parsed);
        return null;
    }
    defer free(parsed.recs.?);

    const count: usize = @intCast(parsed.count);
    const total: usize = 16 + count * 8;
    const raw = malloc(total) orelse {
        _ = PyErr_NoMemory();
        return null;
    };
    defer free(raw);
    const out: [*]u8 = @ptrCast(raw);
    @memset(out[0..16], 0);
    const recs: [*]const u64 = parsed.recs.?;
    @memcpy(out[16..total], std.mem.sliceAsBytes(recs[0..count]));
    return PyBytes_FromStringAndSize(out, @intCast(total));
}

fn pyLoadsTape(_: ?*PyObject, args: ?*PyObject) callconv(.c) ?*PyObject {
    var doc_obj: ?*PyObject = null;
    var tape_obj: ?*PyObject = null;
    if (PyArg_ParseTuple(args, "SS", &doc_obj, &tape_obj) == 0) return null;
    const doc = bytesArg(doc_obj) catch |e| {
        raiseFail(e);
        return null;
    };
    const tape = bytesArg(tape_obj) catch |e| {
        raiseFail(e);
        return null;
    };
    const doc_len = PyBytes_Size(doc_obj);
    const tape_len = PyBytes_Size(tape_obj);
    if (doc_len < 0 or tape_len < 0) return null;
    if (tape_len < 16 or @mod(tape_len - 16, 8) != 0) {
        PyErr_SetString(PyExc_ValueError, "invalid tape");
        return null;
    }
    const count: usize = @intCast(@divTrunc(tape_len - 16, 8));
    const recs: [*]align(1) const u64 = @ptrCast(tape + 16);
    return materialize(doc, @intCast(doc_len), recs, count) catch |e| {
        raiseFail(e);
        return null;
    };
}

/// The typed-DOM path over a freshly produced tape.  Not the default entry
/// point: `loads` stays the measured baseline until this path wins its
/// comparison.
fn pyLoadsDom(_: ?*PyObject, args: ?*PyObject) callconv(.c) ?*PyObject {
    var data: ?*PyObject = null;
    if (PyArg_ParseTuple(args, "S", &data) == 0) return null;
    const p = bytesArg(data) catch |e| {
        raiseFail(e);
        return null;
    };
    const len = PyBytes_Size(data);
    if (len < 0) return null;
    const n: u64 = @intCast(len);

    const parsed = parseTape(p, n);
    if (parsed.status != status_ok) {
        raiseParseFailure(parsed);
        return null;
    }
    defer free(parsed.recs.?);
    const recs: [*]align(1) const u64 = parsed.recs.?;
    return dom.materialize(p, n, recs, @intCast(parsed.count)) catch |e| {
        raiseFail(e);
        return null;
    };
}

/// The typed-DOM path over a caller-supplied packed tape, for measuring the
/// construction change against `_loads_tape` without re-parsing.
fn pyLoadsDomTape(_: ?*PyObject, args: ?*PyObject) callconv(.c) ?*PyObject {
    var doc_obj: ?*PyObject = null;
    var tape_obj: ?*PyObject = null;
    if (PyArg_ParseTuple(args, "SS", &doc_obj, &tape_obj) == 0) return null;
    const doc = bytesArg(doc_obj) catch |e| {
        raiseFail(e);
        return null;
    };
    const tape = bytesArg(tape_obj) catch |e| {
        raiseFail(e);
        return null;
    };
    const doc_len = PyBytes_Size(doc_obj);
    const tape_len = PyBytes_Size(tape_obj);
    if (doc_len < 0 or tape_len < 0) return null;
    if (tape_len < 16 or @mod(tape_len - 16, 8) != 0) {
        PyErr_SetString(PyExc_ValueError, "invalid tape");
        return null;
    }
    const count: usize = @intCast(@divTrunc(tape_len - 16, 8));
    const recs: [*]align(1) const u64 = @ptrCast(tape + 16);
    return dom.materialize(doc, @intCast(doc_len), recs, count) catch |e| {
        raiseFail(e);
        return null;
    };
}

/// The typed-DOM path straight from the parser sink.  The walk emits value
/// events instead of packed records, so no token tape is produced.  Not the
/// default entry point: `loads` stays the measured baseline.
fn pyLoadsDomDirect(_: ?*PyObject, args: ?*PyObject) callconv(.c) ?*PyObject {
    var data: ?*PyObject = null;
    if (PyArg_ParseTuple(args, "S", &data) == 0) return null;
    const p = bytesArg(data) catch |e| {
        raiseFail(e);
        return null;
    };
    const len = PyBytes_Size(data);
    if (len < 0) return null;
    const n: u64 = @intCast(len);

    var out = sink.Outcome{ .status = 0, .reason = 0, .offset = 0 };
    const value = sink.materialize(p, n, &out) catch |e| {
        raiseFail(e);
        return null;
    };
    if (value) |v| return v;
    raiseParseFailure(.{ .status = out.status, .reason = out.reason, .offset = out.offset, .count = 0, .recs = null });
    return null;
}

/// The fused construction entry point, compiled as its own object so the
/// generic walk's direct-sink instantiation keeps its own code layout.
extern fn zigolean_fused_materialize(
    doc: [*]const u8,
    n: u64,
    out: *sink.Outcome,
) ?*PyObject;

fn pyTimeParse(_: ?*PyObject, args: ?*PyObject) callconv(.c) ?*PyObject {
    var data: ?*PyObject = null;
    var iters: isize = 0;
    if (PyArg_ParseTuple(args, "Sn", &data, &iters) == 0) return null;
    if (iters < 1 or iters > 10_000_000) {
        PyErr_SetString(PyExc_ValueError, "iterations out of range");
        return null;
    }
    const p = bytesArg(data) catch |e| {
        raiseFail(e);
        return null;
    };
    const len = PyBytes_Size(data);
    if (len < 0) return null;
    const n: u64 = @intCast(len);
    if (n > max_input) {
        raiseNamed("input_too_long", n);
        return null;
    }
    const bytes: usize = if (n == 0) 8 else @intCast(n * 8);
    const raw = malloc(bytes) orelse {
        _ = PyErr_NoMemory();
        return null;
    };
    defer free(raw);
    const recs: [*]u64 = @ptrCast(@alignCast(raw));

    var out = TapeOutcome{ .status = 0, .reason = 0, .found = 0, .lit = 0, .offset = 0, .count = 0 };
    const t0 = monotonicNanos();
    var z: isize = 0;
    while (z < iters) : (z += 1) {
        _ = leanllvm_json_tape_flat_zig(p, n, max_input, max_depth, max_tokens, recs, n, &out);
        if (out.status != status_ok) {
            raiseParseFailure(.{ .status = out.status, .reason = out.reason, .offset = out.offset, .count = 0, .recs = null });
            return null;
        }
    }
    const t1 = monotonicNanos();
    const seconds = @as(f64, @floatFromInt(t1 - t0)) / 1e9;
    return PyFloat_FromDouble(seconds);
}

// ---------------------------------------------------------------------------
// Encoding: `dumps(obj, /, default=None, option=None)`.
// ---------------------------------------------------------------------------
//
// The walk recognises the exact builtin types; anything else falls through to
// the cached extension adapters (datetime/date/time, uuid.UUID, enum.Enum and
// dataclass instances), then to the optional `default` callable, and only
// then to the unsupported-type refusal.  A container enters the encoder's
// guard before its children are visited, so a repeated container is refused
// as a cycle and a 1025th open container as too deep.  Interpreter calls that
// raise keep their own exception; it is never replaced.

/// The encoder's refusals plus the adapter's own: a CPython call already
/// raised, and that pending exception is the one to return.  `NeedsSnapshot`
/// is not a refusal: it is the signal that the reference-holding walk reached
/// an adapter, so the document is walked again with every open container's
/// members copied before the first interpreter call runs.
const EncodeFailure = json_encode.EncodeError || error{ PyFailure, NeedsSnapshot };

/// The two traversals the adapter instantiates: the original no-option walk,
/// whose container loops carry no option test, and the option-aware walk.
const Walk = enum { plain, options };

const EncodeCtx = struct {
    enc: json_encode.Encoder = .{},
    /// The object an `UnsupportedType` or a key refusal names.
    offender: ?*PyObject = null,
    /// A borrowed, callable `default`; a non-callable or `None` is absent.
    default: ?*PyObject = null,
    /// The refusal's subject, owned: a container snapshot can be released
    /// before the exception is formatted, so a borrowed pointer could dangle.
    offender_owned: bool = false,
    /// Recursion depth of the current `default` chain, not a sibling count.
    default_depth: u32 = 0,
    /// Whether a value in this document can run Python during the walk.  A
    /// true flag makes every container copy its members before any child is
    /// encoded, so a callback that mutates the source cannot change or free
    /// what is being emitted.
    python_capable: bool = false,
};

fn setOffender(ctx: *EncodeCtx, obj: *PyObject) void {
    if (ctx.offender_owned) {
        if (ctx.offender) |old| {
            if (old == obj) return;
            Py_DecRef(old);
        }
    }
    ctx.offender = obj;
    ctx.offender_owned = true;
    Py_IncRef(obj);
}

/// Decode the public `option` argument.  `None` is no flags, an exact `int`
/// contributes its low bits, and any other object is orjson's `Invalid opts`.
/// Bits this build does not implement are accepted and ignored, as they are
/// by orjson; a negative integer is refused.
fn optionFromObject(obj: ?*PyObject) ?json_encode.Options {
    const o = obj orelse return .{};
    if (o == &_Py_NoneStruct) return .{};
    if (!isType(o, @ptrCast(&PyLong_Type))) {
        PyErr_SetString(PyExc_TypeError, "Invalid opts");
        return null;
    }
    var bits: u64 = 0;
    if (long_fast_path) {
        const tag = longTag(o);
        const sign = tag & 3;
        if (sign == 2) {
            PyErr_SetString(PyExc_TypeError, "Invalid opts");
            return null;
        }
        if (sign == 0) {
            // The implemented flags are all below 2^30, so the first digit
            // holds every bit this decoder consults.
            bits = longDigits(o)[0];
        }
    } else {
        var overflow: c_int = 0;
        const value = PyLong_AsLongLongAndOverflow(o, &overflow);
        if (PyErr_Occurred() != null) return null;
        if (overflow < 0 or (overflow == 0 and value < 0)) {
            PyErr_SetString(PyExc_TypeError, "Invalid opts");
            return null;
        }
        if (overflow == 0) bits = @bitCast(@as(i64, value));
    }
    return json_encode.Options.fromBits(bits);
}

fn typeName(obj: ?*PyObject) [*:0]const u8 {
    const o = obj orelse return "object";
    const t: *const PyTypeNamePrefix = @ptrCast(@alignCast(o.ob_type orelse return "object"));
    return t.tp_name;
}

/// Exact-type test: `ob_type` is the address of the builtin's type object.
fn isType(obj: *PyObject, t: *const anyopaque) bool {
    const actual = obj.ob_type orelse return false;
    return @intFromPtr(actual) == @intFromPtr(t);
}

/// The same test against an already loaded `ob_type`.
inline fn typeIs(actual: ?*anyopaque, expected: *const anyopaque) bool {
    return actual != null and @intFromPtr(actual.?) == @intFromPtr(expected);
}

// ---------------------------------------------------------------------------
// Extension adapters: datetime/date/time, uuid.UUID, enum.Enum, dataclasses
// and the optional `default` callable.
// ---------------------------------------------------------------------------
//
// The interpreter's exact type objects are cached once at module init.  A
// cache that could not be filled stays null, and that adapter is simply
// absent: the object then takes `default` or the ordinary refusal.  The
// datetime pointers come from the interpreter's own `datetime.datetime_CAPI`
// capsule, so the struct layout below is the same one CPython built.

/// `datetime.date`, `datetime.datetime`, `datetime.time` and
/// `datetime.timedelta`, in the capsule's order, held as strong references.
var datetime_types = [_]?*anyopaque{ null, null, null };
var timedelta_type: ?*anyopaque = null;
/// `uuid.UUID` and `enum.Enum`, held as strong references.
var uuid_type: ?*anyopaque = null;
var enum_enum: ?*PyTypeObject = null;

/// Fetch the cached adapter types.  A missing module or attribute clears its
/// error and leaves that adapter disabled; module init still succeeds.
fn fetchAdapterTypes() void {
    if (PyCapsule_Import("datetime.datetime_CAPI", 0)) |capsule| {
        const slots: *const [4]?*anyopaque = @ptrCast(@alignCast(capsule));
        datetime_types = .{ slots[0], slots[1], slots[2] };
        timedelta_type = slots[3];
        for (datetime_types) |maybe| {
            if (maybe) |t| Py_IncRef(@as(*PyObject, @ptrCast(@alignCast(t))));
        }
        if (timedelta_type) |t| Py_IncRef(@as(*PyObject, @ptrCast(@alignCast(t))));
    } else {
        PyErr_Clear();
    }
    if (PyImport_ImportModule("uuid")) |module| {
        defer Py_DecRef(module);
        if (PyObject_GetAttrString(module, "UUID")) |cls| {
            if (isType(cls, @ptrCast(&PyType_Type))) {
                uuid_type = cls;
            } else {
                Py_DecRef(cls);
            }
        } else {
            PyErr_Clear();
        }
    } else {
        PyErr_Clear();
    }
    if (PyImport_ImportModule("enum")) |module| {
        defer Py_DecRef(module);
        if (PyObject_GetAttrString(module, "Enum")) |cls| {
            const metaclass: ?*anyopaque = cls.ob_type;
            var is_class = false;
            if (metaclass) |m| {
                is_class = PyType_IsSubtype(
                    @ptrCast(@alignCast(m)),
                    @ptrCast(&PyType_Type),
                ) != 0;
            }
            if (is_class) {
                enum_enum = @ptrCast(cls);
            } else {
                Py_DecRef(cls);
            }
        } else {
            PyErr_Clear();
        }
    } else {
        PyErr_Clear();
    }
}

const TemporalKind = enum { date, datetime, time };

inline fn write2(out: [*]u8, w: usize, v: u32) usize {
    out[w] = '0' + @as(u8, @intCast(v / 10 % 10));
    out[w + 1] = '0' + @as(u8, @intCast(v % 10));
    return w + 2;
}

inline fn write4(out: [*]u8, w: usize, v: u32) usize {
    out[w] = '0' + @as(u8, @intCast(v / 1000 % 10));
    out[w + 1] = '0' + @as(u8, @intCast(v / 100 % 10));
    out[w + 2] = '0' + @as(u8, @intCast(v / 10 % 10));
    out[w + 3] = '0' + @as(u8, @intCast(v % 10));
    return w + 4;
}

/// `HH:MM:SS`, then `.ffffff` only when the microsecond is nonzero.
fn appendClock(out: [*]u8, w0: usize, hour: u32, minute: u32, second: u32, micro: u32) usize {
    var w = w0;
    w = write2(out, w, hour);
    out[w] = ':';
    w += 1;
    w = write2(out, w, minute);
    out[w] = ':';
    w += 1;
    w = write2(out, w, second);
    if (micro != 0) {
        out[w] = '.';
        w += 1;
        w = write2(out, w, micro / 10_000);
        w = write2(out, w, (micro / 100) % 100);
        w = write2(out, w, micro % 100);
    }
    return w;
}

/// A minute-rounded `±HH:MM` suffix.  The exact offset's sign is kept even
/// when the rounded magnitude is zero, so `-1s` prints `-00:00`.
fn appendOffset(out: [*]u8, w0: usize, offset_us: i64) usize {
    var w = w0;
    const negative = offset_us < 0;
    const magnitude: u64 = if (negative) @intCast(-offset_us) else @intCast(offset_us);
    const minutes: u64 = (magnitude + 30_000_000) / 60_000_000;
    out[w] = if (negative) '-' else '+';
    w += 1;
    w = write2(out, w, @intCast(minutes / 60));
    out[w] = ':';
    w += 1;
    w = write2(out, w, @intCast(minutes % 60));
    return w;
}

/// The object's `utcoffset()`: `null` for `None`, otherwise the signed
/// microsecond count.  A Python exception, including one raised by a user
/// `tzinfo`, is left pending and reported through `error.PyFailure`.
fn utcOffsetMicros(obj: *PyObject) EncodeFailure!?i64 {
    const result = PyObject_CallMethod(obj, "utcoffset", "") orelse return error.PyFailure;
    defer Py_DecRef(result);
    if (result == &_Py_NoneStruct) return null;
    const expected = timedelta_type orelse {
        PyErr_SetString(PyExc_TypeError, "utcoffset() is unavailable");
        return error.PyFailure;
    };
    const result_type = result.ob_type orelse {
        PyErr_SetString(PyExc_TypeError, "utcoffset() must return None or datetime.timedelta");
        return error.PyFailure;
    };
    if (PyType_IsSubtype(
        @ptrCast(@alignCast(result_type)),
        @ptrCast(@alignCast(expected)),
    ) == 0) {
        PyErr_SetString(PyExc_TypeError, "utcoffset() must return None or datetime.timedelta");
        return error.PyFailure;
    }
    const raw: [*]const u8 = @ptrCast(result);
    // `PyDateTime_Delta` carries a cached hash before the three int fields.
    const days = @as(*align(1) const i32, @ptrCast(raw + 24)).*;
    const seconds = @as(*align(1) const i32, @ptrCast(raw + 28)).*;
    const micros = @as(*align(1) const i32, @ptrCast(raw + 32)).*;
    return @as(i64, days) * 86_400_000_000 +
        @as(i64, seconds) * 1_000_000 +
        @as(i64, micros);
}

/// The text of one exact temporal value.  A `time` with `tzinfo` is refused
/// before any `utcoffset()` call, exactly as orjson refuses it.
fn formatTemporal(out: *[40]u8, obj: *PyObject, kind: TemporalKind) EncodeFailure![]const u8 {
    const raw: [*]const u8 = @ptrCast(obj);
    const data = raw + 25;
    var w: usize = 0;
    switch (kind) {
        .date => {
            const year = (@as(u32, data[0]) << 8) | @as(u32, data[1]);
            w = write4(out, w, year);
            out[w] = '-';
            w += 1;
            w = write2(out, w, @as(u32, data[2]));
            out[w] = '-';
            w += 1;
            w = write2(out, w, @as(u32, data[3]));
        },
        .time => {
            if (raw[24] != 0) return error.TimeTzinfoSet;
            const micro = (@as(u32, data[3]) << 16) |
                (@as(u32, data[4]) << 8) |
                @as(u32, data[5]);
            w = appendClock(out, w, @as(u32, data[0]), @as(u32, data[1]), @as(u32, data[2]), micro);
        },
        .datetime => {
            const year = (@as(u32, data[0]) << 8) | @as(u32, data[1]);
            w = write4(out, w, year);
            out[w] = '-';
            w += 1;
            w = write2(out, w, @as(u32, data[2]));
            out[w] = '-';
            w += 1;
            w = write2(out, w, @as(u32, data[3]));
            out[w] = 'T';
            w += 1;
            const micro = (@as(u32, data[7]) << 16) |
                (@as(u32, data[8]) << 8) |
                @as(u32, data[9]);
            w = appendClock(out, w, @as(u32, data[4]), @as(u32, data[5]), @as(u32, data[6]), micro);
            if (raw[24] != 0) {
                if (try utcOffsetMicros(obj)) |offset| {
                    w = appendOffset(out, w, offset);
                }
            }
        },
    }
    return out[0..w];
}

fn encodeTemporal(ctx: *EncodeCtx, obj: *PyObject, kind: TemporalKind) EncodeFailure!void {
    var buf: [40]u8 = undefined;
    const text = try formatTemporal(&buf, obj, kind);
    return ctx.enc.stringValue(text);
}

/// The canonical 36-byte text of an exact `uuid.UUID`, assembled here from
/// the instance's `.int`; the UUID slot table is never read.  `null` means
/// this path does not apply -- the tagged `PyLongObject` layout was not
/// confirmed, `.int` could not be read, or the value does not need one to
/// five base-2^30 digits -- and the caller takes the interpreter's `str()`
/// instead.
fn uuidText(out: *[40]u8, obj: *PyObject) EncodeFailure!?[]const u8 {
    if (!long_fast_path) return null;
    const int_obj = PyObject_GetAttrString(obj, "int") orelse {
        PyErr_Clear();
        return null;
    };
    defer Py_DecRef(int_obj);
    if (!typeIs(int_obj.ob_type, @ptrCast(&PyLong_Type))) return null;
    const tag = longTag(int_obj);
    const sign = tag & 3;
    const count = tag >> 3;
    if (sign == 2 or count == 0 or count > 5) return null;
    const digits = longDigits(int_obj);
    // A 128-bit value uses at most eight bits of the fifth digit.
    if (count == 5 and digits[4] > 0xff) return null;
    var value: u128 = digits[0];
    if (count >= 2) value |= @as(u128, digits[1]) << 30;
    if (count >= 3) value |= @as(u128, digits[2]) << 60;
    if (count >= 4) value |= @as(u128, digits[3]) << 90;
    if (count >= 5) value |= @as(u128, digits[4]) << 120;
    const hex = "0123456789abcdef";
    var w: usize = 0;
    var shift: u7 = 124;
    while (true) {
        if (w == 8 or w == 13 or w == 18 or w == 23) {
            out[w] = '-';
            w += 1;
        }
        out[w] = hex[@intCast((value >> shift) & 0xf)];
        w += 1;
        if (shift == 0) break;
        shift -= 4;
    }
    return out[0..w];
}

fn encodeUuidValue(ctx: *EncodeCtx, obj: *PyObject) EncodeFailure!void {
    var buf: [40]u8 = undefined;
    if (try uuidText(&buf, obj)) |text| return ctx.enc.stringValue(text);
    const text = PyObject_Str(obj) orelse return error.PyFailure;
    defer Py_DecRef(text);
    var len: isize = 0;
    const p = PyUnicode_AsUTF8AndSize(text, &len) orelse return error.PyFailure;
    if (len < 0) return error.PyFailure;
    return ctx.enc.stringValue(p[0..@intCast(len)]);
}

/// An enum member encodes as its `.value`, with the member itself on the
/// cycle guard so a value that reaches back to the member is a cycle.
fn encodeEnumValue(comptime mode: Walk, ctx: *EncodeCtx, obj: *PyObject) EncodeFailure!void {
    const value = PyObject_GetAttrString(obj, "value") orelse return error.PyFailure;
    defer Py_DecRef(value);
    _ = try ctx.enc.guard.push(obj);
    defer ctx.enc.guard.pop();
    return encodeValue(mode, ctx, value);
}

/// The type's own `__dataclass_fields__` dictionary, or `null` when the exact
/// type does not own one (a plain subclass therefore is not a dataclass).
/// The result is a new reference, because the member walk can run Python code
/// that mutates the class while its fields are still being read.
fn dataclassFields(obj: *PyObject) EncodeFailure!?*PyObject {
    const ty: *PyTypeObject = @ptrCast(@alignCast(obj.ob_type orelse return null));
    const type_dict = PyType_GetDict(ty) orelse return error.PyFailure;
    defer Py_DecRef(type_dict);
    const fields = PyDict_GetItemString(type_dict, "__dataclass_fields__") orelse return null;
    // A dataclass decorator always installs an exact dict; anything else in
    // that slot is not a dataclass this walker can read.
    if (!isType(fields, @ptrCast(&PyDict_Type))) return null;
    Py_IncRef(fields);
    return fields;
}

/// A dataclass object's members.  The instance carries the cycle guard; the
/// instance `__dict__` and the temporary slots dictionary are only the source
/// of the members and are never pushed.  Keys stay `str`-only and in
/// insertion order whatever `OPT_SORT_KEYS` or `OPT_NON_STR_KEYS` say;
/// `OPT_INDENT_2` still applies through `encodeEntryText`.
fn encodeDataclass(ctx: *EncodeCtx, obj: *PyObject, fields: *PyObject) EncodeFailure!void {
    const dict_attr = PyObject_GetAttrString(obj, "__dict__");
    if (dict_attr) |dict| {
        defer Py_DecRef(dict);
        if (!isType(dict, @ptrCast(&PyDict_Type))) {
            setOffender(ctx, obj);
            return error.UnsupportedType;
        }
        return encodeDataclassMembers(ctx, obj, dict);
    }
    if (PyErr_ExceptionMatches(PyExc_AttributeError) == 0) return error.PyFailure;
    PyErr_Clear();
    // A slots instance has no `__dict__`: collect the set fields into a
    // temporary exact dict in definition order.
    const temp = PyDict_New() orelse return error.PyFailure;
    defer Py_DecRef(temp);
    var pos: isize = 0;
    var name: ?*PyObject = null;
    var ignored: ?*PyObject = null;
    while (PyDict_Next(fields, &pos, &name, &ignored) != 0) {
        const field_name = name orelse return error.PyFailure;
        const value = PyObject_GetAttr(obj, field_name) orelse {
            if (PyErr_ExceptionMatches(PyExc_AttributeError) != 0) {
                PyErr_Clear();
                continue;
            }
            return error.PyFailure;
        };
        const rc = PyDict_SetItem(temp, field_name, value);
        Py_DecRef(value);
        if (rc != 0) return error.PyFailure;
    }
    return encodeDataclassMembers(ctx, obj, temp);
}

fn encodeDataclassMembers(ctx: *EncodeCtx, obj: *PyObject, source_in: *PyObject) EncodeFailure!void {
    var snap: ?*PyObject = null;
    if (ctx.python_capable) snap = PyDict_Copy(source_in) orelse return error.PyFailure;
    defer if (snap) |copy| Py_DecRef(copy);
    const source = snap orelse source_in;
    const head: *const PyDictPrefix = @ptrCast(source);
    const used: usize = if (head.ma_used > 0) @intCast(head.ma_used) else 0;
    var c = json_encode.Cursor.init(&ctx.enc.buf);
    try reserveItems(ctx, &c, used, reserve_per_map_entry);
    try ctx.enc.beginObjectAt(&c, obj, true);
    var walker = DictWalker.init(source);
    var first = true;
    while (try walker.next()) |pair| {
        if (!isType(pair.key, @ptrCast(&PyUnicode_Type))) {
            setOffender(ctx, pair.key);
            return error.NonStringKey;
        }
        const span = unicodeSpan(pair.key) orelse return error.PyFailure;
        try encodeEntryText(ctx, &c, &first, span, pair.value);
    }
    try ctx.enc.endObjectAt(&c, true);
    c.sync();
}

/// The adapter tail: the exact temporal types, an exact UUID, an Enum
/// instance, a dataclass instance, then `default`, then the original
/// unsupported-type refusal.  A type that an adapter claims but that raises
/// its own refusal (a tz-aware `time`) never reaches `default`.
fn encodeAdapter(comptime mode: Walk, ctx: *EncodeCtx, obj: *PyObject) EncodeFailure!void {
    // An adapter or `default` is the only point where the walk can run
    // Python, and both read their object after this line.  The snapshot-free
    // attempt stops here, before any interpreter call, so the retry can copy
    // every open container first.
    if (!ctx.python_capable) return error.NeedsSnapshot;
    const ty = obj.ob_type;
    if (datetime_types[0]) |t| {
        if (typeIs(ty, t)) return encodeTemporal(ctx, obj, .date);
    }
    if (datetime_types[1]) |t| {
        if (typeIs(ty, t)) return encodeTemporal(ctx, obj, .datetime);
    }
    if (datetime_types[2]) |t| {
        if (typeIs(ty, t)) return encodeTemporal(ctx, obj, .time);
    }
    if (uuid_type) |t| {
        if (typeIs(ty, t)) return encodeUuidValue(ctx, obj);
    }
    if (enum_enum) |e| {
        if (ty) |known| {
            if (PyType_IsSubtype(@ptrCast(@alignCast(known)), e) != 0) return encodeEnumValue(mode, ctx, obj);
        }
    }
    if (try dataclassFields(obj)) |fields| {
        defer Py_DecRef(fields);
        return encodeDataclass(ctx, obj, fields);
    }

    const default = ctx.default orelse {
        setOffender(ctx, obj);
        return error.UnsupportedType;
    };
    if (ctx.default_depth >= 255) return error.DefaultRecursionLimit;
    ctx.default_depth += 1;
    defer ctx.default_depth -= 1;
    var call_args = [1]?*PyObject{obj};
    const result = PyObject_Vectorcall(default, &call_args, 1, null) orelse {
        // orjson swallows whatever the callback raised, including a
        // BaseException, and reports the original object's type.
        PyErr_Clear();
        setOffender(ctx, obj);
        return error.UnsupportedType;
    };
    defer Py_DecRef(result);
    return encodeValue(mode, ctx, result);
}

// The scalar reads below take the version-specific CPython 3.12 layout
// directly: an ASCII compact `str` stores its bytes right after
// `PyASCIIObject`, a `PyLongObject` stores the tagged digit count and its
// base-2^30 digits right after `PyObject` (3.12 carries `_PyLongValue` there,
// not a `PyVarObject`), and the exact `list`/`tuple` objects store their item
// array right after their size.  Each is only used after an exact-type check,
// so a subclass keeps the C-API path, and the GIL is held for the whole walk.
const PyASCIIObject = extern struct {
    ob_refcnt: isize,
    ob_type: ?*anyopaque,
    length: isize,
    hash: isize,
    state: u32,
    padding: u32,
};

const PyListPrefix = extern struct {
    ob_base: PyVarObject,
    items: ?[*]*PyObject,
};

/// A tuple has no pointer field: its item array is inline right after the
/// header, so the first item starts at `@sizeOf(PyVarObject)`.
const PyTuplePrefix = extern struct {
    ob_base: PyVarObject,
};

const PyFloatPrefix = extern struct {
    ob_base: PyObject,
    ob_fval: f64,
};

/// An exact `dict` in CPython 3.12: the used count, the kind-tagged version,
/// the keys object, and -- only for a split table -- the per-instance values.
const PyDictPrefix = extern struct {
    ob_base: PyObject,
    ma_used: isize,
    ma_version_tag: u64,
    ma_keys: ?*PyDictKeysObject,
    ma_values: ?[*]?*PyObject,
};

/// The combined keys table.  `dk_indices` is a flexible array; the entries
/// follow it, and `dk_log2_index_bytes` is the base-2 log of their offset.
const PyDictKeysObject = extern struct {
    dk_refcnt: isize,
    dk_log2_size: u8,
    dk_log2_index_bytes: u8,
    dk_kind: u8,
    dk_version: u32,
    dk_usable: isize,
    dk_nentries: isize,
    /// The flexible index array; its first byte is the entries' base.
    dk_indices: [0]u8,
};

/// A general combined entry; a unicode-keys table stores the same pair
/// without the cached hash.  A deleted slot keeps its place with a null
/// value, so insertion order is the order the entries array spells.
const PyDictKeyEntry = extern struct {
    me_hash: isize,
    me_key: ?*PyObject,
    me_value: ?*PyObject,
};

const PyDictUnicodeEntry = extern struct {
    me_key: ?*PyObject,
    me_value: ?*PyObject,
};

const dict_keys_general: u8 = 0;
const dict_keys_unicode: u8 = 1;
const dict_keys_split: u8 = 2;

comptime {
    if (@offsetOf(PyASCIIObject, "length") != 16) @compileError("PyASCIIObject length");
    if (@offsetOf(PyASCIIObject, "state") != 32) @compileError("PyASCIIObject state");
    if (@sizeOf(PyVarObject) != 24) @compileError("PyVarObject layout");
    if (@sizeOf(PyObject) != 16) @compileError("PyObject layout");
    if (@sizeOf(PyListPrefix) != 32) @compileError("PyListObject layout");
    if (@sizeOf(PyTuplePrefix) != 24) @compileError("PyTupleObject header layout");
    if (@sizeOf(PyFloatPrefix) != 24) @compileError("PyFloatObject layout");
    if (@offsetOf(PyFloatPrefix, "ob_fval") != 16) @compileError("PyFloatObject ob_fval");
    if (@sizeOf(PyDictPrefix) != 48) @compileError("PyDictObject layout");
    if (@offsetOf(PyDictPrefix, "ma_keys") != 32) @compileError("PyDictObject ma_keys");
    if (@offsetOf(PyDictPrefix, "ma_values") != 40) @compileError("PyDictObject ma_values");
    if (@offsetOf(PyDictKeysObject, "dk_kind") != 10) @compileError("PyDictKeysObject dk_kind");
    if (@offsetOf(PyDictKeysObject, "dk_nentries") != 24) @compileError("PyDictKeysObject dk_nentries");
    if (@offsetOf(PyDictKeysObject, "dk_indices") != 32) @compileError("PyDictKeysObject dk_indices");
    if (@sizeOf(PyDictKeysObject) != 32) @compileError("PyDictKeysObject size");
    if (@sizeOf(PyDictKeyEntry) != 24) @compileError("PyDictKeyEntry layout");
    if (@sizeOf(PyDictUnicodeEntry) != 16) @compileError("PyDictUnicodeEntry layout");
}

const unicode_ascii: u32 = 1 << 6;
const unicode_compact: u32 = 1 << 5;

/// Distance from the head of a compact ASCII `str` to its bytes.  A CPython
/// 3.12 `PyASCIIObject` either ends at the state field or carries a trailing
/// `wchar_t *`, so the offset is measured once against the interpreter's own
/// UTF-8 pointer instead of assumed; zero disables the in-place read.
var unicode_ascii_data_offset: usize = 0;

/// Distance from the head of a compact non-ASCII `str` to its code units.
/// The object carries its cached UTF-8 length and pointer between the state
/// word and the code units; the offset is measured against two independent
/// probes and stays zero unless both agree on it.
var unicode_units_data_offset: usize = 0;

/// Locate the cached UTF-8 pointer and length of one compact non-ASCII probe
/// and return the code units' offset, or zero when the probe does not expose
/// them where the layout predicts.
fn locateUnicodeUnits(text: []const u8) usize {
    const probe = PyUnicode_FromStringAndSize(text.ptr, @intCast(text.len)) orelse {
        PyErr_Clear();
        return 0;
    };
    defer Py_DecRef(probe);
    var len: isize = 0;
    const cached = PyUnicode_AsUTF8AndSize(probe, &len) orelse {
        PyErr_Clear();
        return 0;
    };
    if (unicode_ascii_data_offset == 0) return 0;
    const head: [*]const u8 = @ptrCast(probe);
    var off: usize = unicode_ascii_data_offset;
    const limit = unicode_ascii_data_offset + 32;
    while (off + @sizeOf(usize) <= limit) : (off += @sizeOf(usize)) {
        const slot = @as(*align(1) const usize, @ptrCast(head + off)).*;
        if (slot == @intFromPtr(cached) and
            off >= 2 * @sizeOf(usize) and
            @as(*align(1) const isize, @ptrCast(head + off - @sizeOf(usize))).* == len)
        {
            return off + @sizeOf(usize);
        }
    }
    return 0;
}

/// Measure where the interpreter keeps a compact ASCII string's bytes, then
/// the cached fields of a compact non-ASCII one.  The interpreter's own
/// accessors report the addresses, so a layout this build does not know
/// simply falls back to them.
fn detectUnicodeLayout() void {
    const probe = PyUnicode_FromStringAndSize("A", 1) orelse {
        PyErr_Clear();
        return;
    };
    defer Py_DecRef(probe);
    var len: isize = 0;
    const data = PyUnicode_AsUTF8AndSize(probe, &len) orelse {
        PyErr_Clear();
        return;
    };
    const raw: [*]const u8 = @ptrCast(probe);
    const delta = @intFromPtr(data) - @intFromPtr(raw);
    if (delta != 40 and delta != 48) return;
    unicode_ascii_data_offset = delta;
    // A two-byte and a four-byte character take different code-unit kinds;
    // both must locate the same header slot before the cache is trusted.
    const bmp = locateUnicodeUnits("\xe2\x98\x83");
    if (bmp == 0) return;
    const astral = locateUnicodeUnits("\xf0\x9f\x98\x80");
    if (astral != bmp) return;
    unicode_units_data_offset = bmp;
}

/// The UTF-8 bytes of an exact `str`: a compact ASCII object is read in
/// place; a compact non-ASCII object whose UTF-8 text the interpreter has
/// already cached is read from that cache, so a text-heavy document makes no
/// C call per repeated string.  Anything else (an uncached non-ASCII string,
/// a lone surrogate, a non-compact object) is converted by the interpreter,
/// which raises on a lone surrogate.  `null` means an exception is set.
inline fn unicodeSpan(obj: *PyObject) ?[]const u8 {
    const head: *const PyASCIIObject = @ptrCast(obj);
    if (unicode_ascii_data_offset != 0 and (head.state & unicode_compact) != 0) {
        const raw: [*]const u8 = @ptrCast(obj);
        if ((head.state & unicode_ascii) != 0) {
            return (raw + unicode_ascii_data_offset)[0..@intCast(head.length)];
        }
        if (unicode_units_data_offset >= 2 * @sizeOf(usize)) {
            const text = @as(
                *align(1) const ?[*]const u8,
                @ptrCast(raw + unicode_units_data_offset - @sizeOf(usize)),
            ).*;
            if (text) |bytes| {
                const length = @as(
                    *align(1) const isize,
                    @ptrCast(raw + unicode_units_data_offset - 2 * @sizeOf(usize)),
                ).*;
                if (length >= 0) return bytes[0..@intCast(length)];
            }
        }
    }
    return unicodeSpanUncached(obj);
}

/// The interpreter call for a string whose UTF-8 text is not cached on the
/// object; kept out of line so the in-place read above stays one branch.
noinline fn unicodeSpanUncached(obj: *PyObject) ?[]const u8 {
    var len: isize = 0;
    const p = PyUnicode_AsUTF8AndSize(obj, &len) orelse return null;
    if (len < 0) return null;
    return p[0..@intCast(len)];
}

inline fn longTag(obj: *PyObject) usize {
    const raw: [*]const u8 = @ptrCast(obj);
    return @as(*const usize, @ptrCast(@alignCast(raw + @sizeOf(PyObject)))).*;
}

fn longDigits(obj: *PyObject) [*]const u32 {
    const raw: [*]const u8 = @ptrCast(obj);
    return @ptrCast(@alignCast(raw + @sizeOf(PyObject) + @sizeOf(usize)));
}

/// True when the tagged `PyLongObject` layout below was confirmed at module
/// init against the interpreter's own objects; otherwise every int takes the
/// interpreter's spelling.
var long_fast_path: bool = false;

/// An exact `int`: the base-2^30 digits are read directly and formatted here
/// while the magnitude fits a `u64`.  A larger integer keeps the
/// interpreter's conversion, including its string-digit limit, which is the
/// only path that can refuse.
///
/// CPython 3.12 gives `PyLongObject` a tagged `lv_tag` where older releases
/// used the `PyVarObject` size: the low two bits are the sign (0 positive,
/// 1 zero, 2 negative) and the remaining bits are the digit count.  The
/// digits begin at byte 24, after `PyObject` and the tag.
inline fn encodeInt(ctx: *EncodeCtx, obj: *PyObject) EncodeFailure!void {
    if (!long_fast_path) return encodeIntSlow(ctx, obj);
    const tag = longTag(obj);
    const sign = tag & 3;
    const count = tag >> 3;
    if (count <= 3) {
        if (sign == 1) return ctx.enc.intMagnitude(false, 0);
        const digits = longDigits(obj);
        var magnitude: u64 = digits[0];
        if (count >= 2) magnitude |= @as(u64, digits[1]) << 30;
        if (count >= 3) {
            if (digits[2] > 15) return encodeIntSlow(ctx, obj);
            magnitude |= @as(u64, digits[2]) << 60;
        }
        return ctx.enc.intMagnitude(sign == 2, magnitude);
    }
    return encodeIntSlow(ctx, obj);
}

/// Confirm the tagged layout once: zero, a positive and a negative one-digit
/// value must all agree with the tag and digit reads.  A build with a
/// different `PyLongObject` leaves the fast path off and keeps the
/// interpreter's conversion.
fn detectLongLayout() void {
    const probes = [_]struct { value: c_longlong, tag: usize, digit: u32 }{
        .{ .value = 0, .tag = 1, .digit = 0 },
        .{ .value = 12345, .tag = (1 << 3), .digit = 12345 },
        .{ .value = -12345, .tag = (1 << 3) | 2, .digit = 12345 },
    };
    for (probes) |probe| {
        const obj = PyLong_FromLongLong(probe.value) orelse {
            PyErr_Clear();
            return;
        };
        defer Py_DecRef(obj);
        if (!isType(obj, @ptrCast(&PyLong_Type))) return;
        if (longTag(obj) != probe.tag) return;
        if (probe.digit != 0 and longDigits(obj)[0] != probe.digit) return;
    }
    long_fast_path = true;
}

fn encodeIntSlow(ctx: *EncodeCtx, obj: *PyObject) EncodeFailure!void {
    const text = PyObject_Str(obj) orelse return error.PyFailure;
    defer Py_DecRef(text);
    var len: isize = 0;
    const p = PyUnicode_AsUTF8AndSize(text, &len) orelse return error.PyFailure;
    if (len < 0) return error.PyFailure;
    return ctx.enc.intDecimal(p[0..@intCast(len)]);
}

/// The scalar dispatch, inline so a container's item loop tests each type
/// once without a call.  Returns false for a container or unsupported object.
inline fn encodeScalar(ctx: *EncodeCtx, obj: *PyObject) EncodeFailure!bool {
    const t = obj.ob_type;
    if (typeIs(t, @ptrCast(&PyLong_Type))) {
        try encodeInt(ctx, obj);
        return true;
    }
    if (typeIs(t, @ptrCast(&PyUnicode_Type))) {
        const span = unicodeSpan(obj) orelse return error.PyFailure;
        try ctx.enc.stringValue(span);
        return true;
    }
    if (typeIs(t, @ptrCast(&PyBool_Type))) {
        try ctx.enc.boolValue(obj == &_Py_TrueStruct);
        return true;
    }
    if (typeIs(t, @ptrCast(&PyFloat_Type))) {
        const head: *const PyFloatPrefix = @ptrCast(obj);
        try ctx.enc.floatValue(head.ob_fval);
        return true;
    }
    if (obj == &_Py_NoneStruct) {
        try ctx.enc.nullValue();
        return true;
    }
    return false;
}

/// Write one value after `encodeScalar` has declined it.  A container does
/// not re-test its items for scalar-ness: `writeItemCursor` does that once.
/// One container's members, copied out before any child can run Python.
/// Each reference is owned; `releaseRefs` drops them after the container is
/// written.
const RefSnapshot = struct {
    items: ?[*]*PyObject = null,
    count: usize = 0,
};

fn snapshotRefs(items: [*]*PyObject, count: usize) EncodeFailure!RefSnapshot {
    if (count == 0) return .{};
    const bytes = std.math.mul(usize, count, @sizeOf(*PyObject)) catch return error.NoMemory;
    const raw = malloc(bytes) orelse return error.NoMemory;
    const copy: [*]*PyObject = @ptrCast(@alignCast(raw));
    var i: usize = 0;
    while (i < count) : (i += 1) {
        copy[i] = items[i];
        Py_IncRef(items[i]);
    }
    return .{ .items = copy, .count = count };
}

fn releaseRefs(snap: RefSnapshot) void {
    if (snap.items) |items| {
        var i: usize = 0;
        while (i < snap.count) : (i += 1) Py_DecRef(items[i]);
        free(@ptrCast(items));
    }
}

/// Estimated bytes one array item and one map entry take in the output.  A
/// container reserves for its member count up front, so a document that fits
/// the estimate is written without another growth.
const reserve_per_array_item: usize = 16;
const reserve_per_map_entry: usize = 40;
/// A small integer's decimal spelling plus its separator; an array whose
/// first member is an exact `int` is sized for that, where the general
/// estimate would reserve several times the text it needs.
const reserve_per_int_item: usize = 6;

/// The item count from which an array loop keeps its write head in a local
/// cursor.  Below it the copy costs more than the memory traffic it avoids.
const local_cursor_min: usize = 32;

/// The member count from which a container reserves output room up front.
const reserve_min_members: usize = 64;

/// Reserve room for a container's members.  A handful of members cannot fill
/// a page on their own, so only a larger container reserves; that keeps a
/// small nested container from touching the buffer at all.  When the reserve
/// does grow the storage, the cursor hands its bytes back first and
/// re-acquires the head afterwards.
inline fn reserveItems(
    ctx: *EncodeCtx,
    c: *json_encode.Cursor,
    count: usize,
    per_item: usize,
) EncodeFailure!void {
    if (count < reserve_min_members) return;
    try reserveItemsSlow(ctx, c, count, per_item);
}

/// The growth step behind `reserveItems`, out of line so a small container
/// pays one compare and no address setup.
noinline fn reserveItemsSlow(
    ctx: *EncodeCtx,
    c: *json_encode.Cursor,
    count: usize,
    per_item: usize,
) EncodeFailure!void {
    const bytes = std.math.mul(usize, count, per_item) catch return;
    const extra = std.math.add(usize, bytes, 64) catch return;
    c.sync();
    try ctx.enc.buf.reserve(extra);
    c.reacquire();
}

/// One array written through a cursor the caller already holds.  A nested
/// container shares its parent's write head, so opening and closing it costs
/// no buffer-length round trip.
///
/// `capable` is the walk's compile-time capability: the reference-holding
/// first pass takes the false instantiation, whose frame carries no snapshot
/// state at all; the copied walk the first adapter forces takes the true one.
/// Both are the same code, so the two walks cannot drift apart.
fn encodeArrayAt(
    comptime mode: Walk,
    comptime capable: bool,
    ctx: *EncodeCtx,
    c: *json_encode.Cursor,
    obj: *PyObject,
    items: [*]*PyObject,
    count: usize,
) EncodeFailure!void {
    const per_item = if (count >= reserve_min_members and
        typeIs(items[0].ob_type, @ptrCast(&PyLong_Type)))
        reserve_per_int_item
    else
        reserve_per_array_item;
    try reserveItems(ctx, c, count, per_item);
    try ctx.enc.beginArrayAt(c, obj, mode == .options);
    var snap = RefSnapshot{};
    if (capable) snap = try snapshotRefs(items, count);
    defer if (capable) releaseRefs(snap);
    const source = if (capable) (snap.items orelse items) else items;
    if (comptime mode == .options) {
        if (ctx.enc.opts.indent_2) {
            try writeIndentedList(ctx, c, source, count);
            return ctx.enc.endArrayAt(c, mode == .options);
        }
    }
    // A long array keeps one write head in this frame's registers; a short
    // container is cheaper to write through the caller's cursor, which a
    // deep chain of small containers would otherwise copy twice per level.
    if (count >= local_cursor_min) {
        var cur = c.*;
        defer c.* = cur;
        var i: usize = 0;
        while (i < count) : (i += 1) {
            if (cur.room() < json_encode.scalar_room) try cur.refill(512);
            if (i != 0) {
                cur.p[0] = ',';
                cur.p += 1;
            }
            try writeItemCursor(mode, ctx, &cur, source[i]);
        }
        return ctx.enc.endArrayAt(&cur, mode == .options);
    }
    var i: usize = 0;
    while (i < count) : (i += 1) {
        if (c.room() < json_encode.scalar_room) try c.refill(512);
        if (i != 0) {
            c.p[0] = ',';
            c.p += 1;
        }
        try writeItemCursor(mode, ctx, c, source[i]);
    }
    return ctx.enc.endArrayAt(c, mode == .options);
}

/// One map written through the caller's cursor.  A Python-capable walk reads
/// a copy: a callback can then add, drop or replace members without touching
/// the bytes being emitted.  The original insertion-order writer stays whole;
/// only a key or layout option enters the general walker.
fn encodeDictAt(
    comptime mode: Walk,
    comptime capable: bool,
    ctx: *EncodeCtx,
    c: *json_encode.Cursor,
    obj: *PyObject,
    used: usize,
) EncodeFailure!void {
    var snap: ?*PyObject = null;
    if (capable) snap = PyDict_Copy(obj) orelse return error.PyFailure;
    defer if (capable) {
        if (snap) |copy| Py_DecRef(copy);
    };
    const source = if (capable) (snap orelse obj) else obj;
    try reserveItems(ctx, c, used, reserve_per_map_entry);
    if (comptime mode == .options) {
        if (ctx.enc.opts.sort_keys or ctx.enc.opts.non_str_keys or ctx.enc.opts.indent_2) {
            return encodeDictWithOptions(ctx, source, obj, c);
        }
    }
    return encodeDict(mode, ctx, source, obj, c);
}

/// Choose the array instantiation for the document's current capability.  The
/// first pass reaches no adapter until this point, so a plain document pays
/// only the branch.
inline fn encodeArrayNested(
    comptime mode: Walk,
    ctx: *EncodeCtx,
    c: *json_encode.Cursor,
    obj: *PyObject,
    items: [*]*PyObject,
    count: usize,
) EncodeFailure!void {
    if (!ctx.python_capable) return encodeArrayAt(mode, false, ctx, c, obj, items, count);
    return encodeArrayAt(mode, true, ctx, c, obj, items, count);
}

inline fn encodeDictNested(
    comptime mode: Walk,
    ctx: *EncodeCtx,
    c: *json_encode.Cursor,
    obj: *PyObject,
    used: usize,
) EncodeFailure!void {
    if (!ctx.python_capable) return encodeDictAt(mode, false, ctx, c, obj, used);
    return encodeDictAt(mode, true, ctx, c, obj, used);
}

fn encodeContainer(comptime mode: Walk, ctx: *EncodeCtx, obj_in: ?*PyObject) EncodeFailure!void {
    const obj = obj_in orelse return error.UnsupportedType;
    if (isType(obj, @ptrCast(&PyList_Type))) {
        const head: *const PyListPrefix = @ptrCast(obj);
        const size = head.ob_base.ob_size;
        if (size < 0) return error.PyFailure;
        var c = json_encode.Cursor.init(&ctx.enc.buf);
        if (head.items) |items| {
            try encodeArrayNested(mode, ctx, &c, obj, items, @intCast(size));
        } else {
            try ctx.enc.beginArrayAt(&c, obj, mode == .options);
            try ctx.enc.endArrayAt(&c, mode == .options);
        }
        c.sync();
        return;
    }
    if (isType(obj, @ptrCast(&PyTuple_Type))) {
        const head: *const PyTuplePrefix = @ptrCast(obj);
        const size = head.ob_base.ob_size;
        if (size < 0) return error.PyFailure;
        var c = json_encode.Cursor.init(&ctx.enc.buf);
        if (size == 0) {
            try ctx.enc.beginArrayAt(&c, obj, mode == .options);
            try ctx.enc.endArrayAt(&c, mode == .options);
        } else {
            const raw: [*]const u8 = @ptrCast(obj);
            const items: [*]*PyObject = @ptrCast(@alignCast(@constCast(raw) + @sizeOf(PyVarObject)));
            try encodeArrayNested(mode, ctx, &c, obj, items, @intCast(size));
        }
        c.sync();
        return;
    }
    if (isType(obj, @ptrCast(&PyDict_Type))) {
        const head: *const PyDictPrefix = @ptrCast(obj);
        const used: usize = if (head.ma_used > 0) @intCast(head.ma_used) else 0;
        var c = json_encode.Cursor.init(&ctx.enc.buf);
        try encodeDictNested(mode, ctx, &c, obj, used);
        c.sync();
        return;
    }
    return encodeAdapter(mode, ctx, obj);
}

fn encodeValue(comptime mode: Walk, ctx: *EncodeCtx, obj_in: ?*PyObject) EncodeFailure!void {
    const obj = obj_in orelse return error.UnsupportedType;
    if (try encodeScalar(ctx, obj)) return;
    return encodeContainer(mode, ctx, obj);
}

/// Write one container item through the container's cursor.  The type test
/// happens once, and a scalar goes straight to the write head, so the buffer's
/// length field is not reloaded and stored between separators and digits.  A
/// nested container gives the bytes back to the buffer before it recurses and
/// re-acquires the head afterwards.
inline fn writeItemCursor(
    comptime mode: Walk,
    ctx: *EncodeCtx,
    c: *json_encode.Cursor,
    obj: *PyObject,
) EncodeFailure!void {
    const t = obj.ob_type;
    if (typeIs(t, @ptrCast(&PyLong_Type))) return writeIntCursor(ctx, c, obj);
    if (typeIs(t, @ptrCast(&PyUnicode_Type))) {
        const span = unicodeSpan(obj) orelse return error.PyFailure;
        if (comptime mode == .plain) return c.putStringReserved(span);
        return c.putString(span);
    }
    // Containers come next: a deep document alternates them with scalars,
    // while the scalar tests that remain rarely match an item in a large
    // array.  An empty container needs no guard entry — no cycle passes
    // through it — only the depth test, and its two bytes go through this
    // cursor.
    if (typeIs(t, @ptrCast(&PyList_Type)) or typeIs(t, @ptrCast(&PyTuple_Type))) {
        const head: *const PyVarObject = @ptrCast(obj);
        const size = head.ob_size;
        if (size < 0) return error.PyFailure;
        if (size == 0) {
            if (ctx.enc.guard.depth >= json_encode.max_depth) return error.DepthExceeded;
            c.p[0] = '[';
            c.p[1] = ']';
            c.p += 2;
            return;
        }
        if (typeIs(t, @ptrCast(&PyList_Type))) {
            const list_head: *const PyListPrefix = @ptrCast(obj);
            const items = list_head.items orelse {
                try ctx.enc.beginArrayAt(c, obj, mode == .options);
                return ctx.enc.endArrayAt(c, mode == .options);
            };
            return encodeArrayNested(mode, ctx, c, obj, items, @intCast(size));
        }
        const raw: [*]const u8 = @ptrCast(obj);
        const items: [*]*PyObject = @ptrCast(@alignCast(@constCast(raw) + @sizeOf(PyVarObject)));
        return encodeArrayNested(mode, ctx, c, obj, items, @intCast(size));
    }
    if (typeIs(t, @ptrCast(&PyDict_Type))) {
        const head: *const PyDictPrefix = @ptrCast(obj);
        const used: usize = if (head.ma_used > 0) @intCast(head.ma_used) else 0;
        if (used == 0) {
            if (ctx.enc.guard.depth >= json_encode.max_depth) return error.DepthExceeded;
            c.p[0] = '{';
            c.p[1] = '}';
            c.p += 2;
            return;
        }
        return encodeDictNested(mode, ctx, c, obj, used);
    }
    if (obj == &_Py_NoneStruct) {
        c.putNullUnchecked();
        return;
    }
    if (typeIs(t, @ptrCast(&PyBool_Type))) {
        c.putBoolUnchecked(obj == &_Py_TrueStruct);
        return;
    }
    if (typeIs(t, @ptrCast(&PyFloat_Type))) {
        const head: *const PyFloatPrefix = @ptrCast(obj);
        return c.putFloatUnchecked(head.ob_fval);
    }
    // An adapter reads its value through the buffer, so the cursor hands the
    // bytes written so far back before the call and re-acquires the head
    // afterwards.
    c.sync();
    try encodeAdapter(mode, ctx, obj);
    c.reacquire();
}

/// One pretty-printed array or tuple: a comma between items, then a newline
/// and two spaces per open container.  The compact loop above stays the
/// original one so the default path pays no per-item option test.
fn writeIndentedList(
    ctx: *EncodeCtx,
    c: *json_encode.Cursor,
    items: [*]*PyObject,
    count: usize,
) EncodeFailure!void {
    const depth = ctx.enc.guard.depth;
    var i: usize = 0;
    while (i < count) : (i += 1) {
        if (c.room() < json_encode.scalar_room) try c.refill(512);
        if (i != 0) try c.putByte(',');
        try c.putNewlineIndent(depth * 2);
        // The indent can consume the reserve; restore the scalar span.
        if (c.room() < json_encode.scalar_room) try c.refill(512);
        ctx.enc.has_items[depth - 1] = true;
        try writeItemCursor(.options, ctx, c, items[i]);
    }
}

/// The integer fast path over a cursor: the same tagged-digit read as
/// `encodeInt`, with the digits written straight into the container's head.
inline fn writeIntCursor(
    ctx: *EncodeCtx,
    c: *json_encode.Cursor,
    obj: *PyObject,
) EncodeFailure!void {
    if (!long_fast_path) {
        c.sync();
        try encodeIntSlow(ctx, obj);
        c.reacquire();
        return;
    }
    const tag = longTag(obj);
    const sign = tag & 3;
    const count = tag >> 3;
    if (count <= 3) {
        if (sign == 1) {
            c.putIntUnchecked(false, 0);
            return;
        }
        const digits = longDigits(obj);
        var magnitude: u64 = digits[0];
        if (count >= 2) magnitude |= @as(u64, digits[1]) << 30;
        if (count >= 3) {
            if (digits[2] > 15) {
                c.sync();
                try encodeIntSlow(ctx, obj);
                c.reacquire();
                return;
            }
            magnitude |= @as(u64, digits[2]) << 60;
        }
        if (ctx.enc.opts.strict_integer and magnitude > json_encode.max_strict_integer)
            return error.StrictInteger;
        c.putIntUnchecked(sign == 2, magnitude);
        return;
    }
    c.sync();
    try encodeIntSlow(ctx, obj);
    c.reacquire();
}

/// One walk over a `dict` in insertion order.  A combined keys table is
/// read in place: its entries array follows the index table, so the
/// interpreter's `PyDict_Next` call per pair is avoided.  A split table (an
/// instance `__dict__` that still shares its keys) and any kind this build
/// does not know keep the interpreter's own iterator.
const DictWalker = struct {
    obj: *PyObject,
    head: *const PyDictPrefix,
    /// `dict_keys_unicode` or `dict_keys_general` for the in-place table;
    /// any other value selects the interpreter iterator.
    fast_kind: u8 = dict_keys_split,
    entries: [*]u8 = undefined,
    count: usize = 0,
    index: usize = 0,
    pos: isize = 0,

    fn init(obj: *PyObject) DictWalker {
        const head: *const PyDictPrefix = @ptrCast(obj);
        var walker = DictWalker{ .obj = obj, .head = head };
        if (head.ma_values == null) {
            if (head.ma_keys) |keys| {
                if (keys.dk_kind != dict_keys_split and keys.dk_log2_index_bytes >= 3 and
                    keys.dk_nentries >= 0)
                {
                    const indices: [*]u8 = @ptrCast(&keys.dk_indices);
                    walker.entries = indices +
                        (@as(usize, 1) << @as(u6, @intCast(keys.dk_log2_index_bytes)));
                    walker.count = @intCast(keys.dk_nentries);
                    walker.fast_kind = keys.dk_kind;
                }
            }
        }
        return walker;
    }

    fn next(self: *DictWalker) EncodeFailure!?DictPair {
        if (self.fast_kind == dict_keys_unicode) {
            const entries: [*]PyDictUnicodeEntry = @ptrCast(@alignCast(self.entries));
            while (self.index < self.count) {
                const index = self.index;
                self.index += 1;
                const value = entries[index].me_value orelse continue;
                const key = entries[index].me_key orelse continue;
                return .{ .key = key, .value = value };
            }
            return null;
        }
        if (self.fast_kind == dict_keys_general) {
            const entries: [*]PyDictKeyEntry = @ptrCast(@alignCast(self.entries));
            while (self.index < self.count) {
                const index = self.index;
                self.index += 1;
                const value = entries[index].me_value orelse continue;
                const key = entries[index].me_key orelse continue;
                return .{ .key = key, .value = value };
            }
            return null;
        }
        var key_obj: ?*PyObject = null;
        var value_obj: ?*PyObject = null;
        if (PyDict_Next(self.obj, &self.pos, &key_obj, &value_obj) == 0) return null;
        return .{
            .key = key_obj orelse return error.PyFailure,
            .value = value_obj orelse return error.PyFailure,
        };
    }
};

const DictPair = struct { key: *PyObject, value: *PyObject };

/// One sorted object.  The pairs are collected first because the serialized
/// key text the comparison needs is exactly what the writer emits.  The
/// stable sort keeps insertion order for two keys that serialize alike.
const SortItem = struct {
    body: []const u8,
    value: *PyObject,
    /// A reference the key text depends on (an enum's value object), kept
    /// alive until the member is written.
    owned: ?*PyObject = null,
};

fn sortItemsLessThan(_: void, lhs: SortItem, rhs: SortItem) bool {
    return std.mem.order(u8, lhs.body, rhs.body) == .lt;
}

/// One `dict` under `OPT_SORT_KEYS`, `OPT_NON_STR_KEYS` or
/// `OPT_INDENT_2`: the general walker collects or validates per entry.
fn encodeDictWithOptions(
    ctx: *EncodeCtx,
    source: *PyObject,
    guard: *PyObject,
    c: *json_encode.Cursor,
) EncodeFailure!void {
    try ctx.enc.beginObjectAt(c, guard, true);
    if (ctx.enc.opts.sort_keys) return encodeSortedDict(ctx, source, c);
    var walker = DictWalker.init(source);
    var first = true;
    while (try walker.next()) |pair| {
        try encodeEntry(ctx, c, &first, pair.key, pair.value);
    }
    return ctx.enc.endObjectAt(c, true);
}

/// One `dict` in insertion order.  A combined keys table is walked in place:
/// its entries array follows the index table, so the interpreter's
/// `PyDict_Next` call per pair is avoided.  A split table (an instance
/// `__dict__` that still shares its keys) and any kind this build does not
/// know keep the interpreter's own iterator.
inline fn encodeDict(
    comptime mode: Walk,
    ctx: *EncodeCtx,
    source: *PyObject,
    guard: *PyObject,
    c: *json_encode.Cursor,
) EncodeFailure!void {
    try ctx.enc.beginObjectAt(c, guard, mode == .options);
    const head: *const PyDictPrefix = @ptrCast(source);
    var first = true;
    if (head.ma_values == null) {
        if (head.ma_keys) |keys| {
            if (keys.dk_kind != dict_keys_split and keys.dk_log2_index_bytes >= 3 and
                keys.dk_nentries >= 0)
            {
                const indices: [*]u8 = @ptrCast(&keys.dk_indices);
                const start: [*]u8 = indices +
                    (@as(usize, 1) << @as(u6, @intCast(keys.dk_log2_index_bytes)));
                const count: usize = @intCast(keys.dk_nentries);
                var i: usize = 0;
                if (keys.dk_kind == dict_keys_unicode) {
                    const entries: [*]PyDictUnicodeEntry = @ptrCast(@alignCast(start));
                    while (i < count) : (i += 1) {
                        const value = entries[i].me_value orelse continue;
                        const key = entries[i].me_key orelse continue;
                        try encodeEntryPlain(mode, ctx, c, &first, key, value);
                    }
                    return ctx.enc.endObjectAt(c, mode == .options);
                }
                if (keys.dk_kind == dict_keys_general) {
                    const entries: [*]PyDictKeyEntry = @ptrCast(@alignCast(start));
                    while (i < count) : (i += 1) {
                        const value = entries[i].me_value orelse continue;
                        const key = entries[i].me_key orelse continue;
                        try encodeEntryPlain(mode, ctx, c, &first, key, value);
                    }
                    return ctx.enc.endObjectAt(c, mode == .options);
                }
            }
        }
    }
    var pos: isize = 0;
    var key_obj: ?*PyObject = null;
    var value: ?*PyObject = null;
    while (PyDict_Next(source, &pos, &key_obj, &value) != 0) {
        const key = key_obj orelse return error.PyFailure;
        const val = value orelse return error.PyFailure;
        try encodeEntryPlain(mode, ctx, c, &first, key, val);
    }
    return ctx.enc.endObjectAt(c, mode == .options);
}

inline fn encodeEntryPlain(
    comptime mode: Walk,
    ctx: *EncodeCtx,
    c: *json_encode.Cursor,
    first: *bool,
    key: *PyObject,
    value: *PyObject,
) EncodeFailure!void {
    if (!isType(key, @ptrCast(&PyUnicode_Type))) {
        setOffender(ctx, key);
        return error.NonStringKey;
    }
    const span = unicodeSpan(key) orelse return error.PyFailure;
    if (c.room() < json_encode.scalar_room) try c.refill(512);
    if (first.*) {
        first.* = false;
    } else {
        c.p[0] = ',';
        c.p += 1;
    }
    if (comptime mode == .plain) {
        try c.putKeyReserved(span);
    } else {
        try c.putKey(span);
    }
    if (c.room() < json_encode.scalar_room) try c.refill(512);
    try writeItemCursor(mode, ctx, c, value);
}

fn encodeSortedDict(ctx: *EncodeCtx, obj: *PyObject, c: *json_encode.Cursor) EncodeFailure!void {
    const head: *const PyDictPrefix = @ptrCast(obj);
    const used: usize = if (head.ma_used > 0) @intCast(head.ma_used) else 0;
    if (used == 0) return ctx.enc.endObjectAt(c, true);
    const item_bytes = std.math.mul(usize, used, @sizeOf(SortItem)) catch return error.NoMemory;
    const arena_bytes = std.math.mul(usize, used, json_encode.key_text_cap) catch
        return error.NoMemory;
    const items_raw = malloc(item_bytes) orelse return error.NoMemory;
    defer free(items_raw);
    const arena_raw = malloc(arena_bytes) orelse return error.NoMemory;
    defer free(arena_raw);
    const items: [*]SortItem = @ptrCast(@alignCast(items_raw));
    const arena: [*]u8 = @ptrCast(arena_raw);

    var walker = DictWalker.init(obj);
    var count: usize = 0;
    defer {
        for (items[0..count]) |item| {
            if (item.owned) |o| Py_DecRef(o);
        }
    }
    while (try walker.next()) |pair| {
        const scratch: *[json_encode.key_text_cap]u8 =
            @ptrCast(arena + count * json_encode.key_text_cap);
        const body = try keyBody(ctx, pair.key, scratch);
        items[count] = .{ .body = body.text, .value = pair.value, .owned = body.owned };
        count += 1;
    }
    std.mem.sort(SortItem, items[0..count], {}, sortItemsLessThan);
    var first = true;
    for (items[0..count]) |item| {
        try encodeEntryText(ctx, c, &first, item.body, item.value);
    }
    return ctx.enc.endObjectAt(c, true);
}

/// The text of one object key plus, when the text lives in a Python object
/// the caller does not otherwise hold, a reference that keeps it alive until
/// the member is written.
const KeyBody = struct {
    text: []const u8,
    owned: ?*PyObject = null,
};

fn temporalKeyBody(
    scratch: *[json_encode.key_text_cap]u8,
    key: *PyObject,
    kind: TemporalKind,
) EncodeFailure![]const u8 {
    var buf: [40]u8 = undefined;
    const text = try formatTemporal(&buf, key, kind);
    @memcpy(scratch[0..text.len], text);
    return scratch[0..text.len];
}

fn uuidKeyBody(scratch: *[json_encode.key_text_cap]u8, key: *PyObject) EncodeFailure![]const u8 {
    if (try uuidText(scratch, key)) |text| return text;
    const text_obj = PyObject_Str(key) orelse return error.PyFailure;
    defer Py_DecRef(text_obj);
    var len: isize = 0;
    const p = PyUnicode_AsUTF8AndSize(text_obj, &len) orelse return error.PyFailure;
    if (len < 0) return error.PyFailure;
    const text = p[0..@intCast(len)];
    if (text.len > scratch.len) return error.NonStringKeyType;
    @memcpy(scratch[0..text.len], text);
    return scratch[0..text.len];
}

/// An enum key takes its value's key form.  A `str` value's text lives in
/// the value object, so that reference is handed to the caller.
fn enumKeyBody(
    ctx: *EncodeCtx,
    key: *PyObject,
    scratch: *[json_encode.key_text_cap]u8,
) EncodeFailure!KeyBody {
    // A member whose value reaches back to itself (or to an enclosing member)
    // is a cycle, just as it is on the value route; the key route therefore
    // takes the same guard.  Without it the recursion has no bound.
    _ = try ctx.enc.guard.push(key);
    defer ctx.enc.guard.pop();
    const value = PyObject_GetAttrString(key, "value") orelse return error.PyFailure;
    const body = keyBody(ctx, value, scratch) catch |err| {
        Py_DecRef(value);
        return err;
    };
    if (body.owned) |inner| {
        Py_DecRef(value);
        return .{ .text = body.text, .owned = inner };
    }
    return .{ .text = body.text, .owned = value };
}

fn keyBody(
    ctx: *EncodeCtx,
    key: *PyObject,
    scratch: *[json_encode.key_text_cap]u8,
) EncodeFailure!KeyBody {
    const t = key.ob_type;
    if (typeIs(t, @ptrCast(&PyUnicode_Type))) {
        return .{ .text = unicodeSpan(key) orelse return error.PyFailure };
    }
    if (!ctx.enc.opts.non_str_keys) {
        setOffender(ctx, key);
        return error.NonStringKey;
    }
    if (typeIs(t, @ptrCast(&PyBool_Type))) {
        return .{ .text = if (key == &_Py_TrueStruct) "true" else "false" };
    }
    if (key == &_Py_NoneStruct) return .{ .text = "null" };
    if (typeIs(t, @ptrCast(&PyLong_Type))) return .{ .text = try intKeyText(key, scratch) };
    if (typeIs(t, @ptrCast(&PyFloat_Type))) {
        const head: *const PyFloatPrefix = @ptrCast(key);
        return .{ .text = try json_encode.keyFloatText(scratch, head.ob_fval) };
    }
    // These key forms read the object through Python (a datetime offset, a
    // UUID string, an Enum value); the snapshot-free walk stops first.
    if (!ctx.python_capable) return error.NeedsSnapshot;
    if (datetime_types[0]) |dt| {
        if (typeIs(t, dt)) return .{ .text = try temporalKeyBody(scratch, key, .date) };
    }
    if (datetime_types[1]) |dt| {
        if (typeIs(t, dt)) return .{ .text = try temporalKeyBody(scratch, key, .datetime) };
    }
    if (datetime_types[2]) |dt| {
        if (typeIs(t, dt)) return .{ .text = try temporalKeyBody(scratch, key, .time) };
    }
    if (uuid_type) |u| {
        if (typeIs(t, u)) return .{ .text = try uuidKeyBody(scratch, key) };
    }
    if (enum_enum) |e| {
        if (t) |known| {
            if (PyType_IsSubtype(@ptrCast(@alignCast(known)), e) != 0) return enumKeyBody(ctx, key, scratch);
        }
    }
    setOffender(ctx, key);
    return error.NonStringKeyType;
}

/// A signed 64-bit integer key, as decimal text.  A larger magnitude is a
/// refusal; `OPT_STRICT_INTEGER` never applies to a key, as in orjson.
fn intKeyText(key: *PyObject, scratch: *[json_encode.key_text_cap]u8) EncodeFailure![]const u8 {
    if (long_fast_path) {
        const tag = longTag(key);
        const sign = tag & 3;
        if (sign == 1) return "0";
        const negative = sign == 2;
        const count = tag >> 3;
        const digits = longDigits(key);
        // The key range is `[-2^63, 2^64 - 1]`, so a positive magnitude may
        // use the whole `u64` and a negative one stops at `2^63`.
        if (count > 3 or (count == 3 and digits[2] > (if (negative) @as(u32, 8) else 15)))
            return error.IntKeyRange;
        var magnitude: u64 = digits[0];
        if (count >= 2) magnitude |= @as(u64, digits[1]) << 30;
        if (count >= 3) magnitude |= @as(u64, digits[2]) << 60;
        const text = json_encode.writeIntText(scratch, negative, magnitude);
        if (!json_encode.decimalWithin64(text, negative)) return error.IntKeyRange;
        return text;
    }
    const text_obj = PyObject_Str(key) orelse return error.PyFailure;
    defer Py_DecRef(text_obj);
    var len: isize = 0;
    const p = PyUnicode_AsUTF8AndSize(text_obj, &len) orelse return error.PyFailure;
    const text = p[0..@intCast(len)];
    const negative = text.len > 0 and text[0] == '-';
    if (!json_encode.decimalWithin64(text, negative)) return error.IntKeyRange;
    if (text.len > json_encode.key_text_cap) return error.IntKeyRange;
    @memcpy(scratch[0..text.len], text);
    return scratch[0..text.len];
}

inline fn encodeEntry(
    ctx: *EncodeCtx,
    c: *json_encode.Cursor,
    first: *bool,
    key: *PyObject,
    value: *PyObject,
) EncodeFailure!void {
    var scratch: [json_encode.key_text_cap]u8 = undefined;
    const body = try keyBody(ctx, key, &scratch);
    defer if (body.owned) |o| Py_DecRef(o);
    return encodeEntryText(ctx, c, first, body.text, value);
}

/// Write one object member from its already-serialized key body.  The compact
/// path is the same bytes as before options existed; `OPT_INDENT_2` puts the
/// newline before the key and one space after the colon.
inline fn encodeEntryText(
    ctx: *EncodeCtx,
    c: *json_encode.Cursor,
    first: *bool,
    body: []const u8,
    value: *PyObject,
) EncodeFailure!void {
    const depth = ctx.enc.guard.depth;
    if (c.room() < json_encode.scalar_room) try c.refill(512);
    if (first.*) {
        first.* = false;
    } else {
        c.p[0] = ',';
        c.p += 1;
    }
    if (ctx.enc.opts.indent_2) {
        try c.putNewlineIndent(depth * 2);
        ctx.enc.has_items[depth - 1] = true;
    }
    try c.putKey(body);
    if (ctx.enc.opts.indent_2) try c.putByte(' ');
    if (c.room() < json_encode.scalar_room) try c.refill(512);
    try writeItemCursor(.options, ctx, c, value);
}

fn raiseEncodeError(ctx: *EncodeCtx, err: json_encode.EncodeError) void {
    switch (err) {
        error.NoMemory => {
            _ = PyErr_NoMemory();
        },
        error.UnsupportedType => {
            _ = PyErr_Format(PyExc_TypeError, "Object of type %s is not JSON serializable", typeName(ctx.offender));
        },
        error.NonStringKey => {
            _ = PyErr_Format(PyExc_TypeError, "Dict keys must be str, not %s", typeName(ctx.offender));
        },
        error.NonStringKeyType => PyErr_SetString(
            PyExc_TypeError,
            "Dict key must be a type serializable with OPT_NON_STR_KEYS",
        ),
        error.IntKeyRange => PyErr_SetString(
            PyExc_TypeError,
            "Dict integer key must be within 64-bit range",
        ),
        error.StrictInteger => PyErr_SetString(
            PyExc_TypeError,
            "Integer exceeds 53-bit range",
        ),
        error.CircularReference => PyErr_SetString(PyExc_ValueError, "Circular reference detected"),
        error.DepthExceeded => PyErr_SetString(PyExc_ValueError, "Nesting depth exceeds 1024"),
        error.NonFiniteFloat => PyErr_SetString(PyExc_ValueError, "Out of range float values are not JSON compliant"),
        error.UnbalancedContainer => PyErr_SetString(PyExc_ValueError, "unbalanced container"),
        error.TimeTzinfoSet => PyErr_SetString(PyExc_TypeError, "datetime.time must not have tzinfo set"),
        error.DefaultRecursionLimit => PyErr_SetString(
            PyExc_TypeError,
            "default serializer exceeds recursion limit",
        ),
    }
}

/// Whether the direct-bytes writer was verified at module init: the private
/// resize is exported, it accepts a private `bytes` object, and it preserves
/// the bytes already written when it moves the storage.
var bytes_sink_ready: bool = false;

/// Confirm the in-place resize before any document is written into one.  A
/// failure clears its own exception and leaves the private-span writer in
/// place, so an interpreter whose `bytes` layout refuses the resize still
/// encodes correctly.
fn verifyBytesSink() void {
    const resize = _PyBytes_Resize orelse return;
    var obj: ?*PyObject = PyBytes_FromStringAndSize("abcd"[0..4].ptr, 4) orelse {
        PyErr_Clear();
        return;
    };
    var p = obj;
    if (resize(&p, 16) != 0) {
        // On failure CPython has already dropped the object.
        PyErr_Clear();
        return;
    }
    obj = p;
    defer Py_DecRef(obj);
    const data = PyBytes_AsString(obj) orelse {
        PyErr_Clear();
        return;
    };
    if (PyBytes_Size(obj) != 16) return;
    if (!std.mem.eql(u8, data[0..4], "abcd")) return;
    bytes_sink_ready = true;
}

/// The encoder's output storage: an uninitialised `bytes` object that grows
/// with the document.  The walk writes into its buffer directly, so the
/// result is never copied and a grown document is a `realloc`, not a
/// fresh span plus a copy.  The object is owned until either `finish` hands
/// it back or `release` drops it on a failed encode.
const BytesSink = struct {
    obj: ?*PyObject = null,

    fn grow(ctx: *anyopaque, old: ?[*]u8, len: usize, new_cap: usize) ?[*]u8 {
        _ = old;
        _ = len;
        const self: *BytesSink = @ptrCast(@alignCast(ctx));
        const resize = _PyBytes_Resize orelse return null;
        var p: ?*PyObject = self.obj;
        if (p == null) {
            p = PyBytes_FromStringAndSize(null, @intCast(new_cap)) orelse return null;
        } else if (resize(&p, @intCast(new_cap)) != 0) {
            // On failure CPython has already dropped the old object.
            self.obj = null;
            return null;
        }
        self.obj = p;
        return PyBytes_AsString(p);
    }

    fn release(ctx: *anyopaque) void {
        const self: *BytesSink = @ptrCast(@alignCast(ctx));
        if (self.obj) |obj| Py_DecRef(obj);
        self.obj = null;
    }

    /// Shrink the object to the bytes actually written.  False means the
    /// resize raised its own exception.
    fn finish(self: *BytesSink, len: usize) bool {
        const resize = _PyBytes_Resize orelse return false;
        var p: ?*PyObject = self.obj;
        if (resize(&p, @intCast(len)) != 0) {
            self.obj = null;
            return false;
        }
        self.obj = p;
        return true;
    }

    fn take(self: *BytesSink) ?*PyObject {
        const obj = self.obj;
        self.obj = null;
        return obj;
    }
};

/// Walk one document.  A walk that holds containers by reference stops at
/// the first adapter and is repeated with each container's members copied, so
/// a plain document never pays for the possibility that a callback runs.  The
/// option-aware walk is used when a layout or key option is set, the original
/// no-option walk otherwise.
fn encodeDocument(
    ctx: *EncodeCtx,
    opts: json_encode.Options,
    obj: ?*PyObject,
    owner: ?json_encode.Owner,
) EncodeFailure!void {
    while (true) {
        const attempt = if (opts.indent_2 or opts.non_str_keys or opts.sort_keys)
            encodeValue(.options, ctx, obj)
        else
            encodeValue(.plain, ctx, obj);
        attempt catch |err| {
            if (err != error.NeedsSnapshot or ctx.python_capable) return err;
            // The reference-holding walk reached an adapter before running
            // Python.  Drop the partial document, the offending reference,
            // and the open-guard state; the retry copies every container
            // before its first interpreter call.
            ctx.python_capable = true;
            if (ctx.offender_owned) {
                if (ctx.offender) |old| Py_DecRef(old);
                ctx.offender = null;
                ctx.offender_owned = false;
            }
            ctx.enc.buf.deinit();
            if (owner) |o| ctx.enc.buf.setOwner(o);
            ctx.enc.guard.reset();
            ctx.default_depth = 0;
            continue;
        };
        return;
    }
}

/// The public encoder entry: `dumps(obj, /, default=None, option=None)`.
/// `obj` is positional-only; `default` is used only when callable and
/// `option` accepts orjson's `OPT_*` integers.  The result is a `bytes`
/// object the walk wrote into directly when the private resize is available,
/// or a copy of a private span otherwise.
fn pyDumps(_: ?*PyObject, args: [*]const ?*PyObject, nargs: isize, kwnames: ?*PyObject) callconv(.c) ?*PyObject {
    if (nargs > 3) {
        _ = PyErr_Format(
            PyExc_TypeError,
            "dumps() takes from 1 to 3 positional arguments but %zd were given",
            nargs,
        );
        return null;
    }
    var default_obj: ?*PyObject = if (nargs >= 2) args[1] else null;
    var option_obj: ?*PyObject = if (nargs >= 3) args[2] else null;
    if (kwnames) |names| {
        const count = PyTuple_Size(names);
        if (count < 0) return null;
        var i: isize = 0;
        while (i < count) : (i += 1) {
            const name = PyTuple_GetItem(names, i) orelse return null;
            const span = unicodeSpan(name) orelse return null;
            if (std.mem.eql(u8, span, "default")) {
                if (nargs >= 2) {
                    PyErr_SetString(PyExc_TypeError, "dumps() got multiple values for argument 'default'");
                    return null;
                }
                default_obj = args[@intCast(nargs + i)];
            } else if (std.mem.eql(u8, span, "option")) {
                if (nargs >= 3) {
                    PyErr_SetString(PyExc_TypeError, "dumps() got multiple values for argument 'option'");
                    return null;
                }
                option_obj = args[@intCast(nargs + i)];
            } else {
                _ = PyErr_Format(
                    PyExc_TypeError,
                    "dumps() got an unexpected keyword argument '%.*s'",
                    @as(c_int, @intCast(span.len)),
                    span.ptr,
                );
                return null;
            }
        }
    }
    if (nargs == 0) {
        PyErr_SetString(PyExc_TypeError, "dumps() missing 1 required positional argument: 'obj'");
        return null;
    }
    const opts = optionFromObject(option_obj) orelse return null;
    // A `default` that is not callable is not an error: orjson ignores it.
    const default_callable: ?*PyObject =
        if (default_obj != null and PyCallable_Check(default_obj) != 0) default_obj else null;
    // The encoder's guard arrays are large and only the slots a container
    // opens are ever read, so the context starts undefined and its live
    // fields are written one by one.  A struct literal here would copy
    // fourteen kilobytes of defaults on every call.
    var ctx: EncodeCtx = undefined;
    ctx.enc.buf.reset();
    ctx.enc.guard.reset();
    ctx.enc.opts = opts;
    ctx.offender = null;
    ctx.offender_owned = false;
    ctx.default = default_callable;
    ctx.default_depth = 0;
    // A document that reaches no adapter and never calls `default` cannot run
    // Python, so it needs no container snapshot.  A callable `default` may run
    // on any member, so it starts with the copied walk; an adapter aborts the
    // reference-holding walk at its first call site and the document is
    // walked again with members copied.  Plain documents therefore pay no
    // capability walk of their own.
    ctx.python_capable = default_callable != null;
    var bytes_sink: BytesSink = .{};
    const owner: ?json_encode.Owner = if (bytes_sink_ready) .{
        .ctx = @ptrCast(&bytes_sink),
        .grow = &BytesSink.grow,
        .release = &BytesSink.release,
    } else null;
    if (owner) |o| ctx.enc.buf.setOwner(o);
    defer ctx.enc.deinit();
    defer if (ctx.offender_owned) Py_DecRef(ctx.offender);
    encodeDocument(&ctx, opts, args[0], owner) catch |err| switch (err) {
        // The retrying walk cannot ask for another retry.
        error.NeedsSnapshot => {
            PyErr_SetString(PyExc_ValueError, "dumps() snapshot retry did not converge");
            return null;
        },
        // The interpreter's exception is already set and must not be replaced.
        error.PyFailure => return null,
        else => {
            raiseEncodeError(&ctx, @errorCast(err));
            return null;
        },
    };
    if (opts.append_newline) {
        ctx.enc.buf.appendByte('\n') catch {
            _ = PyErr_NoMemory();
            return null;
        };
    }

    // A document small enough to stay in the inline span has no bytes object
    // yet; everything larger was written into the object the sink owns, and
    // is only trimmed to length here.
    if (bytes_sink.obj == null) {
        const text = ctx.enc.buf.bytes();
        return PyBytes_FromStringAndSize(text.ptr, @intCast(text.len));
    }
    if (!bytes_sink.finish(ctx.enc.buf.len)) return null;
    return bytes_sink.take();
}

var methods = [_]PyMethodDef{
    .{
        .ml_name = "loads",
        .ml_meth = @ptrCast(&pyLoads),
        .ml_flags = METH_FASTCALL | METH_KEYWORDS,
        .ml_doc = "loads(data, /) -> object\n\nDecode one complete JSON document from bytes, bytearray, memoryview, or str.",
    },
    .{
        .ml_name = "dumps",
        .ml_meth = @ptrCast(&pyDumps),
        .ml_flags = METH_FASTCALL | METH_KEYWORDS,
        .ml_doc = "dumps(obj, /, default=None, option=None) -> bytes\n\nEncode one object as strict JSON bytes.  `default` is an optional callable for objects no native type or adapter claims; `option` is a bitwise-or of the OPT_* flags.",
    },
    .{
        .ml_name = "_parse_tape",
        .ml_meth = @ptrCast(&pyParseTape),
        .ml_flags = METH_VARARGS,
        .ml_doc = "Parse to the packed tape only; measurement hook.",
    },
    .{
        .ml_name = "_loads_tape",
        .ml_meth = @ptrCast(&pyLoadsTape),
        .ml_flags = METH_VARARGS,
        .ml_doc = "Materialise a packed tape; measurement hook.",
    },
    .{
        .ml_name = "_loads_dom",
        .ml_meth = @ptrCast(&pyLoadsDom),
        .ml_flags = METH_VARARGS,
        .ml_doc = "Decode through the typed DOM and direct builder; measurement hook.",
    },
    .{
        .ml_name = "_loads_dom_tape",
        .ml_meth = @ptrCast(&pyLoadsDomTape),
        .ml_flags = METH_VARARGS,
        .ml_doc = "Materialise a packed tape through the typed DOM; measurement hook.",
    },
    .{
        .ml_name = "_loads_dom_direct",
        .ml_meth = @ptrCast(&pyLoadsDomDirect),
        .ml_flags = METH_VARARGS,
        .ml_doc = "Decode through the parser sink and direct builder; measurement hook.",
    },
    .{
        .ml_name = "_loads_fused",
        .ml_meth = @ptrCast(&pyLoadsFused),
        .ml_flags = METH_FASTCALL,
        .ml_doc = "Decode through the fused single-pass parser; measurement hook over the `loads` path.",
    },
    .{
        .ml_name = "_time_parse",
        .ml_meth = @ptrCast(&pyTimeParse),
        .ml_flags = METH_VARARGS,
        .ml_doc = "Run the producer `iterations` times and return the seconds.",
    },
    .{ .ml_name = null, .ml_meth = null, .ml_flags = 0, .ml_doc = null },
};

var module_def = PyModuleDef{
    .m_base = .{
        .ob_base = .{ .ob_refcnt = 1, .ob_type = null },
        .m_init = null,
        .m_index = 0,
        .m_copy = null,
    },
    .m_name = "_zigolean_json",
    .m_doc = "Zig JSON parser with direct CPython object construction.",
    .m_size = -1,
    .m_methods = &methods,
    .m_slots = null,
    .m_traverse = null,
    .m_clear = null,
    .m_free = null,
};

/// Add one `OPT_*` flag with orjson's integer value.
fn addOption(m: ?*PyObject, name: [*:0]const u8, value: u64) bool {
    const obj = PyLong_FromLongLong(@intCast(value)) orelse return false;
    defer Py_DecRef(obj);
    return PyModule_AddObjectRef(m, name, obj) == 0;
}

export fn PyInit__zigolean_json() ?*PyObject {
    const m = PyModule_Create2(&module_def, PYTHON_API_VERSION) orelse return null;
    detectUnicodeLayout();
    detectLongLayout();
    fetchAdapterTypes();
    verifyBytesSink();
    const exc = PyErr_NewException("zigolean_json.DecodeError", PyExc_ValueError, null) orelse {
        Py_DecRef(m);
        return null;
    };
    if (PyModule_AddObjectRef(m, "DecodeError", exc) != 0) {
        Py_DecRef(exc);
        Py_DecRef(m);
        return null;
    }
    decode_error = exc;
    const flags = [_]struct { name: [*:0]const u8, value: u64 }{
        .{ .name = "OPT_INDENT_2", .value = json_encode.opt_indent_2 },
        .{ .name = "OPT_NON_STR_KEYS", .value = json_encode.opt_non_str_keys },
        .{ .name = "OPT_SORT_KEYS", .value = json_encode.opt_sort_keys },
        .{ .name = "OPT_STRICT_INTEGER", .value = json_encode.opt_strict_integer },
        .{ .name = "OPT_APPEND_NEWLINE", .value = json_encode.opt_append_newline },
    };
    for (flags) |flag| {
        if (!addOption(m, flag.name, flag.value)) {
            Py_DecRef(m);
            return null;
        }
    }
    return m;
}
