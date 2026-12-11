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
const METH_FASTCALL: c_int = 0x0080;
const PYTHON_API_VERSION: c_int = 1013;

extern fn PyArg_ParseTuple(args: ?*PyObject, format: [*:0]const u8, ...) c_int;
extern fn PyBytes_AsString(o: ?*PyObject) ?[*]u8;
extern fn PyBytes_Size(o: ?*PyObject) isize;
extern fn PyBytes_FromStringAndSize(s: ?[*]const u8, n: isize) ?*PyObject;
extern fn Py_IncRef(o: ?*PyObject) void;
extern fn Py_DecRef(o: ?*PyObject) void;
extern fn PyList_New(n: isize) ?*PyObject;
extern fn PyList_Append(l: ?*PyObject, item: ?*PyObject) c_int;
extern fn PyDict_New() ?*PyObject;
extern fn PyDict_SetItem(d: ?*PyObject, k: ?*PyObject, v: ?*PyObject) c_int;
extern fn PyUnicode_DecodeUTF8(s: [*]const u8, n: isize, errors: [*:0]const u8) ?*PyObject;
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
extern fn PyTuple_Pack(n: isize, ...) ?*PyObject;
extern fn PyModule_Create2(def: ?*PyModuleDef, apiver: c_int) ?*PyObject;
extern fn PyModule_AddObjectRef(m: ?*PyObject, name: [*:0]const u8, o: ?*PyObject) c_int;
extern var PyExc_ValueError: ?*PyObject;
extern var PyExc_TypeError: ?*PyObject;
extern var _Py_NoneStruct: PyObject;
extern var _Py_TrueStruct: PyObject;
extern var _Py_FalseStruct: PyObject;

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

fn pyLoads(_: ?*PyObject, args: ?*PyObject) callconv(.c) ?*PyObject {
    var data: ?*PyObject = null;
    if (PyArg_ParseTuple(args, "S", &data) == 0) return null;
    const p = bytesArg(data) catch |e| {
        raiseFail(e);
        return null;
    };
    const len = PyBytes_Size(data);
    if (len < 0) return null;
    const n: u64 = @intCast(len);

    // A record names its span in 30-bit fields, so the tape path cannot
    // represent a larger document.  The fused parser names every offset in
    // 64-bit fields and stages no tape; it decodes those documents, leaving
    // memory as the only document-length bound.
    if (n > max_input) {
        var out = sink.Outcome{ .status = 0, .reason = 0, .offset = 0 };
        if (zigolean_fused_materialize(p, n, &out)) |value| return value;
        raiseFusedFailure(&out);
        return null;
    }

    const parsed = parseTape(p, n);
    if (parsed.status != status_ok) {
        raiseParseFailure(parsed);
        return null;
    }
    defer free(parsed.recs.?);
    const recs: [*]align(1) const u64 = parsed.recs.?;
    return materialize(p, n, recs, @intCast(parsed.count)) catch |e| {
        raiseFail(e);
        return null;
    };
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

/// The fused path: its own single-pass parser, which builds Python values
/// where it recognises them instead of staging positions and walking them.
/// A short document (at most 64 bytes) is offered first to a bounded direct
/// builder, which hands anything it cannot build back to this parser.  Not
/// the default entry point; `_loads_fused` exists for measurement.
/// The one argument arrives directly (`METH_FASTCALL`), so a tiny document's
/// call pays no argument-tuple allocation.  An argument count other than one
/// raises the same TypeError text `PyArg_ParseTuple` raised before the
/// calling-convention change, and a refused argument is converted once more
/// through that conversion so its text is unchanged too.
fn pyLoadsFused(_: ?*PyObject, args: [*]const ?*PyObject, nargs: isize) callconv(.c) ?*PyObject {
    if (nargs != 1) {
        _ = PyErr_Format(PyExc_TypeError, "function takes exactly 1 argument (%zd given)", nargs);
        return null;
    }
    const p = PyBytes_AsString(args[0]) orelse {
        // `PyBytes_AsString` words a non-bytes refusal as "expected bytes, X
        // found", while the retained hook's argument conversion words it as
        // "argument 1 must be bytes, not X".  The conversion is the only
        // place the caller-visible sentence is produced, so the refused
        // argument goes through it once.
        PyErr_Clear();
        if (PyTuple_Pack(1, args[0])) |tuple| {
            var data: ?*PyObject = null;
            _ = PyArg_ParseTuple(tuple, "S", &data);
            Py_DecRef(tuple);
        }
        return null;
    };
    const len = PyBytes_Size(args[0]);
    if (len < 0) return null;
    const n: u64 = @intCast(len);

    var out = sink.Outcome{ .status = 0, .reason = 0, .offset = 0 };
    const value = zigolean_fused_materialize(p, n, &out);
    if (value) |v| return v;
    raiseFusedFailure(&out);
    return null;
}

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

var methods = [_]PyMethodDef{
    .{
        .ml_name = "loads",
        .ml_meth = @ptrCast(&pyLoads),
        .ml_flags = METH_VARARGS,
        .ml_doc = "loads(data: bytes) -> object\n\nDecode one complete JSON document.",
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
        .ml_doc = "Decode through the parser sink with values built at their events; measurement hook.",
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

export fn PyInit__zigolean_json() ?*PyObject {
    const m = PyModule_Create2(&module_def, PYTHON_API_VERSION) orelse return null;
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
    return m;
}
