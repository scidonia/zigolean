// zigolean_dom.zig -- typed DOM over the parser tape, and a direct CPython
// builder that constructs lists in place and dicts with known-hash inserts.
//
// ZP1/ZP2 of `docs/planning/python-zig-fast-dag.md`.  The first version still
// consumes the packed token tape (`leanllvm_json_tape_flat_zig`); ZP3 replaces
// that input with a parser sink.  This file is hot-path code: it does not
// allocate a Python object per tape record beyond the value it represents and
// never appends to a list.
//
// The CPython declarations are the version-specific public ABI for CPython
// 3.12 on x86-64 Linux, the same basis the extension already uses.  The list
// layout and the compact ASCII string data offset are ABI facts for that
// interpreter: `_PyDict_NewPresized` and `_PyDict_SetItem_KnownHash` are
// exported by CPython, and `PyUnicode_New(len, 0x7F)` returns a compact ASCII
// object whose bytes begin after `PyASCIIObject`.

const std = @import("std");

pub const Fail = error{ PyError, NoMemory, BadTape };

// ---------------------------------------------------------------------------
// CPython 3.12 ABI.
// ---------------------------------------------------------------------------

pub const PyObject = extern struct {
    ob_refcnt: isize,
    ob_type: ?*anyopaque,
};

const PyListObject = extern struct {
    ob_base: PyObject,
    ob_size: isize,
    ob_item: ?[*]?*PyObject,
    allocated: isize,
};

const PyASCIIObject = extern struct {
    ob_base: PyObject,
    length: isize,
    hash: isize,
    state: u32,
};

extern fn PyUnicode_New(size: isize, maxchar: u32) ?*PyObject;
extern fn PyUnicode_FromStringAndSize(s: [*]const u8, n: isize) ?*PyObject;
extern fn PyList_New(n: isize) ?*PyObject;
extern fn PyDict_New() ?*PyObject;
extern fn _PyDict_NewPresized(minused: isize) ?*PyObject;
extern fn _PyDict_SetItem_KnownHash(d: ?*PyObject, k: ?*PyObject, v: ?*PyObject, hash: isize) c_int;
extern fn PyObject_Hash(o: ?*PyObject) isize;
extern fn PyLong_FromLongLong(v: c_longlong) ?*PyObject;
extern fn PyLong_FromUnsignedLongLong(v: c_ulonglong) ?*PyObject;
extern fn PyLong_FromString(s: [*:0]const u8, pend: ?*?[*:0]u8, base: c_int) ?*PyObject;
extern fn PyFloat_FromDouble(d: f64) ?*PyObject;
extern fn PyOS_string_to_double(s: [*:0]const u8, endptr: ?*?[*:0]u8, overflow_exception: ?*PyObject) f64;
extern fn PyErr_Occurred() ?*PyObject;
extern fn Py_IncRef(o: ?*PyObject) void;
extern fn Py_DecRef(o: ?*PyObject) void;
extern var _Py_NoneStruct: PyObject;
extern var _Py_TrueStruct: PyObject;
extern var _Py_FalseStruct: PyObject;
extern fn malloc(n: usize) ?*anyopaque;
extern fn free(p: ?*anyopaque) void;

// ---------------------------------------------------------------------------
// Tape vocabulary.  `Token.tag` in `ParseNative.lean`.
// ---------------------------------------------------------------------------

const max_frames = 128;
const span_mask: u64 = 0x3FFFFFFF;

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

// ---------------------------------------------------------------------------
// Typed nodes.  A container's children are a contiguous run in `kids`;
// `aux` is that run's first index and `len` its element count.  An object's
// run alternates the key node and the value node.  A string node holds the
// body span (quotes removed) and whether an escape needs decoding.  An
// integer or float node holds the converted value; a span node is the
// fallback for a value the fast conversion cannot represent.
// ---------------------------------------------------------------------------

const Tag = enum(u8) {
    null_value,
    true_value,
    false_value,
    uint_value,
    int_value,
    int_span,
    float_value,
    string,
    array,
    object,
};

const Node = struct {
    aux: u64,
    len: u32,
    tag: Tag,
    flags: u8,
};

pub const Dom = struct {
    doc: [*]const u8,
    nodes: []Node,
    kids: []u32,
    node_count: u32,
    root: u32,

    pub fn deinit(self: *Dom) void {
        freeSlice(Node, self.nodes);
        freeSlice(u32, self.kids);
        self.nodes = &.{};
        self.kids = &.{};
    }
};

fn freeSlice(comptime T: type, s: []T) void {
    if (s.len != 0) free(@ptrCast(s.ptr));
}

/// Keep the optimisation from rewriting `malloc` followed by a zero fill into
/// `calloc`, which the wheel's dynamic-surface audit does not admit.
noinline fn untrackedAlloc(n: usize) ?*anyopaque {
    return malloc(n);
}

fn allocSlice(comptime T: type, len: usize) Fail![]T {
    if (len == 0) return @constCast(&[_]T{});
    if (len > std.math.maxInt(usize) / @sizeOf(T)) return error.NoMemory;
    const raw = untrackedAlloc(len * @sizeOf(T)) orelse return error.NoMemory;
    const ptr: [*]T = @ptrCast(@alignCast(raw));
    return ptr[0..len];
}

// ---------------------------------------------------------------------------
// String-body scratch for escaped strings and NUL-terminated fallback spans.
// ---------------------------------------------------------------------------

const Scratch = struct {
    ptr: ?[*]u8 = null,
    cap: usize = 0,

    fn ensure(self: *Scratch, len: usize) Fail![]u8 {
        if (len > self.cap) {
            var new_cap: usize = if (self.cap == 0) 256 else self.cap;
            while (new_cap < len) {
                if (new_cap > std.math.maxInt(usize) / 2) return error.NoMemory;
                new_cap *= 2;
            }
            const raw = malloc(new_cap) orelse return error.NoMemory;
            if (self.ptr) |old| free(old);
            self.ptr = @ptrCast(raw);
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

// ---------------------------------------------------------------------------
// Span classification.  The tape fold and the parser sink both turn a
// document span into a typed node here, so int/float/big-integer typing and
// the escape flag have one implementation.
// ---------------------------------------------------------------------------

/// Classify a string span that carries both quotes into a `.string` node.
fn classifyString(doc: [*]const u8, n: u64, start: u64, stop: u64) Fail!Node {
    if (stop > n or start + 2 > stop) return error.BadTape;
    if (doc[start] != '"' or doc[stop - 1] != '"') return error.BadTape;
    const body_start = start + 1;
    const body_len = stop - start - 2;
    const body = doc + body_start;
    var has_escape = false;
    var k: usize = 0;
    while (k < body_len) : (k += 1) {
        if (body[k] == '\\') {
            has_escape = true;
            break;
        }
    }
    return .{
        .aux = body_start,
        .len = @intCast(body_len),
        .tag = .string,
        .flags = if (has_escape) 1 else 0,
    };
}

fn integerNode(p: [*]const u8, len: usize) ?Node {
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
            return .{ .aux = @as(u64, @bitCast(@as(i64, std.math.minInt(i64)))), .len = 0, .tag = .int_value, .flags = 0 };
        }
        return .{ .aux = @as(u64, @bitCast(-@as(i64, @intCast(mag)))), .len = 0, .tag = .int_value, .flags = 0 };
    }
    return .{ .aux = mag, .len = 0, .tag = .uint_value, .flags = 0 };
}

/// Classify a number lexeme into an integer, a float, or an integer span the
/// direct builder still has to convert.
fn classifyNumber(doc: [*]const u8, n: u64, start: u64, stop: u64, scratch: *Scratch) Fail!Node {
    if (stop > n or start >= stop) return error.BadTape;
    const p = doc + start;
    const len: usize = @intCast(stop - start);
    // The same lexical filter the tape fold applies before handing a span
    // to `PyLong_FromString`, whose grammar is wider than JSON's.
    if (p[0] != '-' and (p[0] < '0' or p[0] > '9')) return error.BadTape;
    var k: usize = 0;
    var is_float = false;
    while (k < len) : (k += 1) {
        switch (p[k]) {
            '0'...'9', '-', '+', '.', 'e', 'E' => {},
            else => return error.BadTape,
        }
        if (p[k] == '.' or p[k] == 'e' or p[k] == 'E') is_float = true;
    }
    if (!is_float) {
        if (integerNode(p, len)) |node| return node;
        return .{ .aux = start, .len = @intCast(len), .tag = .int_span, .flags = 0 };
    }
    // The DOM carries a typed float.  CPython's own conversion preserves the
    // tape fold's exact overflow, underflow and rounding behaviour and keeps
    // the object out of the libc symbol surface.
    const z = try cString(doc, start, len, scratch);
    const d = PyOS_string_to_double(z, null, null);
    if (PyErr_Occurred() != null) return error.PyError;
    return .{ .aux = @as(u64, @bitCast(d)), .len = 0, .tag = .float_value, .flags = 0 };
}

// ---------------------------------------------------------------------------
// DOM construction.  The state machine mirrors the token stream exactly, so
// a tampered tape with a trailing comma, a close token in a value position,
// or a cut in the middle is refused with `BadTape`.
// ---------------------------------------------------------------------------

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

const no_parent: u32 = std.math.maxInt(u32);

const Frame = struct {
    is_object: bool,
    state: FrameState,
    node: u32,
};

const DomBuilder = struct {
    doc: [*]const u8,
    n: u64,
    recs: [*]align(1) const u64,
    count: usize,
    nodes: []Node,
    parents: []u32,
    counts: []u32,
    node_count: u32 = 0,
    frames: [max_frames]Frame = undefined,
    depth: usize = 0,
    root: ?u32 = null,
    i: usize = 0,
    scratch: Scratch = .{},

    fn currentParent(self: *DomBuilder) u32 {
        return if (self.depth == 0) no_parent else self.frames[self.depth - 1].node;
    }

    fn addNode(self: *DomBuilder, node: Node, parent: u32) Fail!u32 {
        if (self.node_count >= self.nodes.len) return error.BadTape;
        const idx = self.node_count;
        self.nodes[idx] = node;
        self.parents[idx] = parent;
        self.node_count += 1;
        if (parent != no_parent) {
            if (self.counts[parent] == std.math.maxInt(u32)) return error.BadTape;
            self.counts[parent] += 1;
        }
        return idx;
    }

    fn stringNode(self: *DomBuilder, w: u64, parent: u32) Fail!u32 {
        return self.addNode(try classifyString(
            self.doc,
            self.n,
            (w >> 4) & span_mask,
            (w >> 34) & span_mask,
        ), parent);
    }

    fn numberNode(self: *DomBuilder, w: u64, parent: u32) Fail!u32 {
        return self.addNode(try classifyNumber(
            self.doc,
            self.n,
            (w >> 4) & span_mask,
            (w >> 34) & span_mask,
            &self.scratch,
        ), parent);
    }

    /// Consume one value record.  A scalar becomes a node and is returned; a
    /// container becomes a node and a frame, and null is returned.  Each node
    /// records its parent so the child runs can be laid out after the pass.
    fn consumeValue(self: *DomBuilder) Fail!?u32 {
        if (self.i >= self.count) return error.BadTape;
        const w = self.recs[self.i];
        const kind = w & 0xF;
        const parent = self.currentParent();
        switch (kind) {
            tag_open_bracket, tag_open_brace => {
                if (self.depth == max_frames) return error.BadTape;
                const is_object = kind == tag_open_brace;
                const idx = try self.addNode(.{
                    .aux = 0,
                    .len = 0,
                    .tag = if (is_object) .object else .array,
                    .flags = 0,
                }, parent);
                self.frames[self.depth] = .{
                    .is_object = is_object,
                    .state = if (is_object) .object_first else .array_first,
                    .node = idx,
                };
                self.depth += 1;
                self.i += 1;
                return null;
            },
            tag_string => {
                const idx = try self.stringNode(w, parent);
                self.i += 1;
                return idx;
            },
            tag_number => {
                const idx = try self.numberNode(w, parent);
                self.i += 1;
                return idx;
            },
            tag_null, tag_true, tag_false => {
                const idx = try self.addNode(.{
                    .aux = 0,
                    .len = 0,
                    .tag = switch (kind) {
                        tag_null => .null_value,
                        tag_true => .true_value,
                        else => .false_value,
                    },
                    .flags = 0,
                }, parent);
                self.i += 1;
                return idx;
            },
            else => return error.BadTape,
        }
    }

    fn closeFrame(self: *DomBuilder) Fail!?u32 {
        const f = self.frames[self.depth - 1];
        self.depth -= 1;
        if (self.depth == 0) return f.node;
        const parent = &self.frames[self.depth - 1];
        parent.state = if (parent.is_object) .object_after else .array_after;
        return null;
    }
};

pub fn buildDom(
    doc: [*]const u8,
    n: u64,
    recs: [*]align(1) const u64,
    count: usize,
) Fail!Dom {
    if (count == 0 or count > std.math.maxInt(u32)) return error.BadTape;
    const nodes = try allocSlice(Node, count);
    errdefer freeSlice(Node, nodes);
    // Parents and per-container child counts share one allocation; only the
    // count half needs zeroing.
    const layout = try allocSlice(u32, count * 2);
    errdefer freeSlice(u32, layout);
    const parents = layout[0..count];
    const counts = layout[count..];
    @memset(counts, 0);

    var b = DomBuilder{
        .doc = doc,
        .n = n,
        .recs = recs,
        .count = count,
        .nodes = nodes,
        .parents = parents,
        .counts = counts,
    };
    defer b.scratch.deinit();

    while (b.root == null) {
        if (b.i >= b.count) return error.BadTape;
        const kind = b.recs[b.i] & 0xF;

        if (b.depth == 0) {
            if (try b.consumeValue()) |v| b.root = v;
            continue;
        }

        const f = &b.frames[b.depth - 1];
        switch (f.state) {
            .array_first, .array_value => {
                if (kind == tag_close_bracket) {
                    if (f.state != .array_first) return error.BadTape;
                    b.i += 1;
                    if (try b.closeFrame()) |v| b.root = v;
                } else if (try b.consumeValue()) |_| {
                    f.state = .array_after;
                }
            },
            .array_after => {
                switch (kind) {
                    tag_comma => {
                        b.i += 1;
                        f.state = .array_value;
                    },
                    tag_close_bracket => {
                        b.i += 1;
                        if (try b.closeFrame()) |v| b.root = v;
                    },
                    else => return error.BadTape,
                }
            },
            .object_first, .object_key => {
                switch (kind) {
                    tag_close_brace => {
                        if (f.state != .object_first) return error.BadTape;
                        b.i += 1;
                        if (try b.closeFrame()) |v| b.root = v;
                    },
                    tag_string => {
                        _ = try b.stringNode(b.recs[b.i], f.node);
                        b.i += 1;
                        f.state = .colon;
                    },
                    else => return error.BadTape,
                }
            },
            .colon => {
                if (kind != tag_colon) return error.BadTape;
                b.i += 1;
                f.state = .object_value;
            },
            .object_value => {
                if (try b.consumeValue()) |_| {
                    f.state = .object_after;
                }
            },
            .object_after => {
                switch (kind) {
                    tag_comma => {
                        b.i += 1;
                        f.state = .object_key;
                    },
                    tag_close_brace => {
                        b.i += 1;
                        if (try b.closeFrame()) |v| b.root = v;
                    },
                    else => return error.BadTape,
                }
            },
        }
    }

    if (b.i != b.count) return error.BadTape;
    const root = b.root orelse return error.BadTape;
    return layoutDom(doc, nodes, layout, b.node_count, root);
}

/// Turn per-parent child counts into disjoint offsets, allocate the child
/// index array and fill each parent's run in node order (keys precede their
/// values).  `layout` holds the parents in its first `nodes.len` slots and
/// the counts in the rest; on success ownership of `nodes` moves into the
/// `Dom` and `layout` is freed, on error both stay with the caller.
fn layoutDom(
    doc: [*]const u8,
    nodes: []Node,
    layout: []u32,
    node_count: u32,
    root: u32,
) Fail!Dom {
    const cap = nodes.len;
    if (layout.len != cap * 2) return error.BadTape;
    if (node_count == 0 or node_count > cap or root >= node_count) return error.BadTape;
    const parents = layout[0..cap];
    const counts = layout[cap..];

    // Every non-root node has exactly one parent, so the direct children of
    // all containers total `node_count - 1` entries.
    var running: u32 = 0;
    var idx: u32 = 0;
    while (idx < node_count) : (idx += 1) {
        const cnt = counts[idx];
        switch (nodes[idx].tag) {
            .array => {
                nodes[idx].len = cnt;
                nodes[idx].aux = running;
                running += cnt;
            },
            .object => {
                if (cnt % 2 != 0) return error.BadTape;
                nodes[idx].len = cnt / 2;
                nodes[idx].aux = running;
                running += cnt;
            },
            else => if (cnt != 0) return error.BadTape,
        }
    }
    if (running != node_count - 1) return error.BadTape;

    const kids = try allocSlice(u32, running);
    errdefer freeSlice(u32, kids);
    idx = 0;
    while (idx < node_count) : (idx += 1) {
        counts[idx] = switch (nodes[idx].tag) {
            .array, .object => @intCast(nodes[idx].aux),
            else => 0,
        };
    }
    idx = 0;
    while (idx < node_count) : (idx += 1) {
        const parent = parents[idx];
        if (parent != no_parent) {
            if (parent >= node_count) return error.BadTape;
            const pos = counts[parent];
            if (pos >= running) return error.BadTape;
            kids[pos] = idx;
            counts[parent] = pos + 1;
        }
    }

    // The layout scratch is not part of the DOM; all fallible work is done.
    freeSlice(u32, layout);
    return .{
        .doc = doc,
        .nodes = nodes[0..node_count],
        .kids = kids,
        .node_count = node_count,
        .root = root,
    };
}

// ---------------------------------------------------------------------------
// Parser sink.  The validate-only walk emits container, key, string, number
// and literal events instead of packed records; the sink records the same
// nodes, parents and per-container counts `DomBuilder` does and lays them out
// with `layoutDom`.  Its `doc` is the caller's document, which outlives the
// walk (the staging window is freed before `buildValue` reads the spans).
// ---------------------------------------------------------------------------

const SinkFrame = struct {
    is_object: bool,
    node: u32,
};

const initial_nodes = 64;

pub const Sink = struct {
    doc: [*]const u8,
    n: u64,
    nodes: []Node,
    layout: []u32,
    node_count: u32 = 0,
    frames: [max_frames]SinkFrame = undefined,
    depth: usize = 0,
    root: ?u32 = null,
    scratch: Scratch = .{},

    pub fn init(doc: [*]const u8, n: u64) Sink {
        return .{
            .doc = doc,
            .n = n,
            .nodes = @constCast(&[_]Node{}),
            .layout = @constCast(&[_]u32{}),
        };
    }

    pub fn deinit(self: *Sink) void {
        freeSlice(Node, self.nodes);
        freeSlice(u32, self.layout);
        self.scratch.deinit();
        self.nodes = @constCast(&[_]Node{});
        self.layout = @constCast(&[_]u32{});
    }

    fn grow(self: *Sink) Fail!void {
        const old_cap = self.nodes.len;
        const cap = if (old_cap == 0) initial_nodes else old_cap * 2;
        if (cap <= old_cap or cap > std.math.maxInt(u32)) return error.NoMemory;
        const new_nodes = try allocSlice(Node, cap);
        errdefer freeSlice(Node, new_nodes);
        const new_layout = try allocSlice(u32, cap * 2);
        errdefer freeSlice(u32, new_layout);
        // Zero the counts half first, then move the parents and the nonzero
        // counts across.
        @memset(new_layout[cap..], 0);
        if (self.node_count != 0) {
            const used: usize = self.node_count;
            @memcpy(new_nodes[0..used], self.nodes[0..used]);
            @memcpy(new_layout[0..used], self.layout[0..used]);
            @memcpy(new_layout[cap .. cap + used], self.layout[old_cap .. old_cap + used]);
        }
        freeSlice(Node, self.nodes);
        freeSlice(u32, self.layout);
        self.nodes = new_nodes;
        self.layout = new_layout;
    }

    fn currentParent(self: *Sink) u32 {
        return if (self.depth == 0) no_parent else self.frames[self.depth - 1].node;
    }

    fn addNode(self: *Sink, node: Node, parent: u32) Fail!u32 {
        if (self.node_count == self.nodes.len) try self.grow();
        const idx = self.node_count;
        self.nodes[idx] = node;
        self.layout[idx] = parent;
        self.node_count += 1;
        if (parent != no_parent) {
            if (parent >= idx) return error.BadTape;
            const counts = self.layout[self.nodes.len..];
            if (counts[parent] == std.math.maxInt(u32)) return error.BadTape;
            counts[parent] += 1;
        }
        return idx;
    }

    fn addValue(self: *Sink, node: Node) Fail!void {
        const parent = self.currentParent();
        const idx = try self.addNode(node, parent);
        if (self.depth == 0) self.root = idx;
    }

    fn beginContainer(self: *Sink, is_object: bool) Fail!void {
        if (self.depth == max_frames) return error.BadTape;
        const parent = self.currentParent();
        const idx = try self.addNode(.{
            .aux = 0,
            .len = 0,
            .tag = if (is_object) .object else .array,
            .flags = 0,
        }, parent);
        self.frames[self.depth] = .{ .is_object = is_object, .node = idx };
        self.depth += 1;
    }

    fn endContainer(self: *Sink, is_object: bool) Fail!void {
        if (self.depth == 0) return error.BadTape;
        const frame = self.frames[self.depth - 1];
        if (frame.is_object != is_object) return error.BadTape;
        self.depth -= 1;
        if (self.depth == 0) self.root = frame.node;
    }

    pub fn beginArray(self: *Sink) Fail!void {
        try self.beginContainer(false);
    }

    pub fn beginObject(self: *Sink) Fail!void {
        try self.beginContainer(true);
    }

    pub fn endArray(self: *Sink) Fail!void {
        try self.endContainer(false);
    }

    pub fn endObject(self: *Sink) Fail!void {
        try self.endContainer(true);
    }

    /// An object member's key: a string node whose parent is the object.
    pub fn key(self: *Sink, quote: u32, close: u32) Fail!void {
        if (self.depth == 0) return error.BadTape;
        const frame = self.frames[self.depth - 1];
        if (!frame.is_object) return error.BadTape;
        const node = try classifyString(self.doc, self.n, quote, @as(u64, close) + 1);
        _ = try self.addNode(node, frame.node);
    }

    pub fn string(self: *Sink, quote: u32, close: u32) Fail!void {
        try self.addValue(try classifyString(self.doc, self.n, quote, @as(u64, close) + 1));
    }

    pub fn number(self: *Sink, start: u32, stop: u32) Fail!void {
        try self.addValue(try classifyNumber(self.doc, self.n, start, stop, &self.scratch));
    }

    pub fn boolean(self: *Sink, value: bool) Fail!void {
        try self.addValue(.{
            .aux = 0,
            .len = 0,
            .tag = if (value) .true_value else .false_value,
            .flags = 0,
        });
    }

    pub fn nullValue(self: *Sink) Fail!void {
        try self.addValue(.{ .aux = 0, .len = 0, .tag = .null_value, .flags = 0 });
    }

    pub fn finish(self: *Sink) Fail!Dom {
        if (self.depth != 0) return error.BadTape;
        const root = self.root orelse return error.BadTape;
        if (self.node_count == 0) return error.BadTape;
        const nodes = self.nodes;
        const layout = self.layout;
        self.nodes = @constCast(&[_]Node{});
        self.layout = @constCast(&[_]u32{});
        errdefer freeSlice(Node, nodes);
        errdefer freeSlice(u32, layout);
        return layoutDom(self.doc, nodes, layout, self.node_count, root);
    }
};

// ---------------------------------------------------------------------------
// Direct CPython construction.
// ---------------------------------------------------------------------------

fn unicodeFromUtf8(p: [*]const u8, len: usize) Fail!*PyObject {
    // The producer validated the document's UTF-8, so every body is either
    // copied straight into a compact ASCII object or handed to the UTF-8
    // decoder with no scratch copy.
    var i: usize = 0;
    var ascii = true;
    while (i + 8 <= len) : (i += 8) {
        const w = std.mem.readInt(u64, @as(*const [8]u8, @ptrCast(p + i)), .little);
        if (w & 0x8080808080808080 != 0) {
            ascii = false;
            break;
        }
    }
    if (ascii) {
        while (i < len) : (i += 1) {
            if (p[i] & 0x80 != 0) {
                ascii = false;
                break;
            }
        }
    }
    if (ascii) {
        const u = PyUnicode_New(@intCast(len), 0x7F) orelse return error.PyError;
        // `PyUnicode_New` allocates `len + 1` data bytes and leaves the last
        // one zero, so copying the body alone keeps the string terminated.
        if (len != 0) {
            const base: [*]u8 = @ptrCast(u);
            const data = base + @sizeOf(PyASCIIObject);
            @memcpy(data[0..len], p[0..len]);
        }
        return u;
    }
    return PyUnicode_FromStringAndSize(p, @intCast(len)) orelse error.PyError;
}

fn decodeEscaped(body: [*]const u8, len: usize, scratch: *Scratch) Fail![]u8 {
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
    return out[0..o];
}

fn cString(doc: [*]const u8, start: u64, len: usize, scratch: *Scratch) Fail![*:0]const u8 {
    const buf = try scratch.ensure(len + 1);
    const p = doc + start;
    @memcpy(buf[0..len], p[0..len]);
    buf[len] = 0;
    return @ptrCast(buf.ptr);
}

fn buildScalar(dom: *const Dom, node: Node, scratch: *Scratch) Fail!*PyObject {
    switch (node.tag) {
        .null_value => {
            Py_IncRef(&_Py_NoneStruct);
            return &_Py_NoneStruct;
        },
        .true_value => {
            Py_IncRef(&_Py_TrueStruct);
            return &_Py_TrueStruct;
        },
        .false_value => {
            Py_IncRef(&_Py_FalseStruct);
            return &_Py_FalseStruct;
        },
        .uint_value => return PyLong_FromUnsignedLongLong(node.aux) orelse error.PyError,
        .int_value => return PyLong_FromLongLong(@as(i64, @bitCast(node.aux))) orelse error.PyError,
        .float_value => return PyFloat_FromDouble(@as(f64, @bitCast(node.aux))) orelse error.PyError,
        .int_span => {
            const z = try cString(dom.doc, node.aux, node.len, scratch);
            return PyLong_FromString(z, null, 10) orelse error.PyError;
        },
        .string => {
            const body = dom.doc + node.aux;
            if (node.flags == 0) return unicodeFromUtf8(body, node.len);
            const decoded = try decodeEscaped(body, node.len, scratch);
            return PyUnicode_FromStringAndSize(decoded.ptr, @intCast(decoded.len)) orelse error.PyError;
        },
        else => return error.BadTape,
    }
}

fn buildArray(dom: *const Dom, node: Node, values: []?*PyObject) Fail!*PyObject {
    const n: usize = @intCast(node.len);
    const list = PyList_New(@intCast(n)) orelse return error.PyError;
    const lp: *PyListObject = @ptrCast(@alignCast(list));
    var j: usize = 0;
    while (j < n) : (j += 1) {
        const child = dom.kids[@intCast(node.aux + j)];
        const ci: usize = child;
        if (ci >= values.len or values[ci] == null) {
            // Unwind the slots already transferred; `Py_DecRef` must not see
            // the list's unfilled tail.
            lp.ob_size = @intCast(j);
            Py_DecRef(list);
            return error.BadTape;
        }
        lp.ob_item.?[j] = values[ci];
        values[ci] = null;
    }
    return list;
}

fn buildObject(dom: *const Dom, node: Node, values: []?*PyObject) Fail!*PyObject {
    const n: usize = @intCast(node.len);
    const dict = if (n == 0)
        (PyDict_New() orelse return error.PyError)
    else
        (_PyDict_NewPresized(@intCast(n)) orelse return error.PyError);

    var p: usize = 0;
    while (p < n) : (p += 1) {
        const key_idx = dom.kids[@intCast(node.aux + 2 * p)];
        const val_idx = dom.kids[@intCast(node.aux + 2 * p + 1)];
        const ki: usize = key_idx;
        const vi: usize = val_idx;
        if (ki >= values.len or vi >= values.len) {
            Py_DecRef(dict);
            return error.BadTape;
        }
        const key = values[ki] orelse {
            Py_DecRef(dict);
            return error.BadTape;
        };
        const val = values[vi] orelse {
            Py_DecRef(dict);
            return error.BadTape;
        };
        const hash = PyObject_Hash(key);
        if (hash == -1) {
            Py_DecRef(dict);
            return error.PyError;
        }
        if (_PyDict_SetItem_KnownHash(dict, key, val, hash) != 0) {
            Py_DecRef(dict);
            return error.PyError;
        }
        // `PyDict_SetItem` holds its own references.
        Py_DecRef(key);
        values[key_idx] = null;
        Py_DecRef(val);
        values[val_idx] = null;
    }
    return dict;
}

/// Construct the Python tree bottom-up.  A node's children always have a
/// higher index, so a reverse sweep sees every child before its parent and
/// each child reference moves exactly once into its container.
pub fn buildValue(dom: *const Dom) Fail!*PyObject {
    const count: usize = dom.node_count;
    if (dom.root >= dom.node_count) return error.BadTape;
    const values = try allocSlice(?*PyObject, count);
    defer freeSlice(?*PyObject, values);

    var scratch = Scratch{};
    defer scratch.deinit();

    // Every slot this sweep builds already has its children built.  A failed
    // node decrefs only the built tail it has not transferred yet.
    var cursor: usize = count;
    errdefer {
        var k = cursor + 1;
        while (k < count) : (k += 1) {
            if (values[k]) |o| Py_DecRef(o);
        }
    }

    while (cursor > 0) {
        cursor -= 1;
        const node = dom.nodes[cursor];
        values[cursor] = switch (node.tag) {
            .array => try buildArray(dom, node, values),
            .object => try buildObject(dom, node, values),
            else => try buildScalar(dom, node, &scratch),
        };
    }

    const root_idx: usize = dom.root;
    if (root_idx >= values.len) return error.BadTape;
    const root = values[root_idx] orelse return error.BadTape;
    values[root_idx] = null;
    return root;
}

/// Build and materialise in one call.  The DOM owns only its two flat arrays,
/// both freed before this returns.
pub fn materialize(
    doc: [*]const u8,
    n: u64,
    recs: [*]align(1) const u64,
    count: usize,
) Fail!*PyObject {
    var dom = try buildDom(doc, n, recs, count);
    defer dom.deinit();
    return buildValue(&dom);
}
