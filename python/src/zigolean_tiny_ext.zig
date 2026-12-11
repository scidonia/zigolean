// zigolean_tiny_ext.zig -- the bounded direct builder for short documents.
//
// The single pass in `zigolean_fused_ext.zig` keeps a value stack, container
// frames and one dispatch per value, which a short document pays before it has
// built anything.  This module is the bounded alternative: a recursive
// descent that holds each container's children in a local slot array and
// builds the container once.  It is accept-only.  A refusal, an escape, a
// lexeme that needs scratch, or any construction failure unwinds what it
// built and returns null, so the caller runs the single pass and every
// refusal, reason, offset and error text stays the single pass's own.
//
// The object is compiled separately from the fused parser so its code does
// not shift that parser's hot functions; it is imported by the build backend
// as a root object and is not a package entry point.

const std = @import("std");
const dom = @import("zigolean_dom.zig");

const PyObject = dom.PyObject;
const Fail = dom.Fail;

/// A document of at most this many bytes is small enough for the bounded
/// builder: its containers' children fit the fixed local slot arrays below,
/// and no number lexeme can reach the interpreter's digit limit.
const tiny_bound: u64 = dom.tiny_document_bytes;

/// A flat run consumes at least two bytes per child (a byte and a comma), so
/// this bound covers every frame a document of `tiny_bound` bytes can hold.
const tiny_items = tiny_bound / 2 + 2;

const TinyError = Fail || error{Fallback};

/// The bytes that end a scalar run: whitespace, the six structural bytes and
/// the quote.  A scalar token is the run between two of them.
const token_end: [256]bool = blk: {
    var t: [256]bool = @splat(false);
    for ([_]u8{ ' ', '\t', '\n', '\r', '{', '}', '[', ']', ',', ':', '"' }) |c| t[c] = true;
    break :blk t;
};

inline fn isWs(c: u8) bool {
    return c == ' ' or c == '\n' or c == '\r' or c == '\t';
}

inline fn isDigit(c: u8) bool {
    return c >= '0' and c <= '9';
}

inline fn isRunEnd(c: u8) bool {
    return token_end[c];
}

fn isNoncharacter(cp: u32) bool {
    return (cp >= 0xFDD0 and cp <= 0xFDEF) or (cp & 0xFFFE) == 0xFFFE;
}

/// The exact powers of ten a decimal's binary scaling can use, the same table
/// and the same construction rule as the single pass's number path.
const pow10 = [_]f64{
    1e0,  1e1,  1e2,  1e3,  1e4,  1e5,  1e6,  1e7,
    1e8,  1e9,  1e10, 1e11, 1e12, 1e13, 1e14, 1e15,
    1e16, 1e17, 1e18, 1e19, 1e20, 1e21, 1e22,
};

const Tiny = struct {
    doc: [*]const u8,
    n: u64,
    i: u64 = 0,

    fn skipWs(self: *Tiny) void {
        const d = self.doc;
        const n = self.n;
        var i = self.i;
        while (i < n) {
            if (!isWs(d[@intCast(i)])) break;
            i += 1;
        }
        self.i = i;
    }

    fn run(self: *Tiny) TinyError!*PyObject {
        self.skipWs();
        const result = try self.value();
        self.skipWs();
        if (self.i != self.n) {
            dom.release(result);
            return error.Fallback;
        }
        return result;
    }

    fn value(self: *Tiny) TinyError!*PyObject {
        const i = self.i;
        if (i >= self.n) return error.Fallback;
        return switch (self.doc[@intCast(i)]) {
            '{' => self.object(),
            '[' => self.array(),
            '"' => self.string(),
            '-', '0'...'9' => self.number(),
            't', 'f', 'n' => self.literal(),
            else => error.Fallback,
        };
    }

    fn array(self: *Tiny) TinyError!*PyObject {
        self.i += 1;
        self.skipWs();
        if (self.i < self.n and self.doc[@intCast(self.i)] == ']') {
            self.i += 1;
            return try dom.newListFromRefs(&[_]?*PyObject{});
        }
        var items: [tiny_items]?*PyObject = undefined;
        var count: usize = 0;
        errdefer {
            var k: usize = 0;
            while (k < count) : (k += 1) {
                if (items[k]) |o| dom.release(o);
            }
        }
        while (true) {
            items[count] = try self.value();
            count += 1;
            self.skipWs();
            if (self.i >= self.n) return error.Fallback;
            const c = self.doc[@intCast(self.i)];
            if (c == ']') {
                self.i += 1;
                break;
            }
            if (c != ',') return error.Fallback;
            self.i += 1;
            self.skipWs();
        }
        const list = try dom.newListFromRefs(items[0..count]);
        count = 0;
        return list;
    }

    fn object(self: *Tiny) TinyError!*PyObject {
        self.i += 1;
        self.skipWs();
        if (self.i < self.n and self.doc[@intCast(self.i)] == '}') {
            self.i += 1;
            return try dom.newDictFromRefs(&[_]?*PyObject{});
        }
        var items: [tiny_items]?*PyObject = undefined;
        var count: usize = 0;
        errdefer {
            var k: usize = 0;
            while (k < count) : (k += 1) {
                if (items[k]) |o| dom.release(o);
            }
        }
        while (true) {
            if (self.i >= self.n or self.doc[@intCast(self.i)] != '"')
                return error.Fallback;
            items[count] = try self.string();
            count += 1;
            self.skipWs();
            if (self.i >= self.n or self.doc[@intCast(self.i)] != ':')
                return error.Fallback;
            self.i += 1;
            self.skipWs();
            items[count] = try self.value();
            count += 1;
            self.skipWs();
            if (self.i >= self.n) return error.Fallback;
            const c = self.doc[@intCast(self.i)];
            if (c == '}') {
                self.i += 1;
                break;
            }
            if (c != ',') return error.Fallback;
            self.i += 1;
            self.skipWs();
        }
        const dict = try dom.newDictFromRefs(items[0..count]);
        count = 0;
        return dict;
    }

    /// A string body without an escape: ASCII fills the compact ASCII layout,
    /// a validated UTF-8 body fills the width its widest code point selects.
    /// A backslash, a control byte, an invalid sequence or a raw noncharacter
    /// sends the whole document to the single pass.
    fn string(self: *Tiny) TinyError!*PyObject {
        const d = self.doc;
        const n = self.n;
        const start = self.i;
        var i = start + 1;
        var high = false;
        var nchars: usize = 0;
        var maxchar: u32 = 0;
        while (i < n) {
            const c = d[@intCast(i)];
            if (c == '"') {
                const body_start = start + 1;
                const len: usize = @intCast(i - body_start);
                const body = d + @as(usize, @intCast(body_start));
                self.i = i + 1;
                if (!high) return try dom.newAsciiString(body, len);
                return try dom.newUnicodeKnown(body, len, nchars, maxchar);
            }
            if (c == '\\' or c < 0x20) return error.Fallback;
            if (c < 0x80) {
                nchars += 1;
                i += 1;
                continue;
            }
            high = true;
            const step = dom.utf8StepStrict(d, @intCast(i), n) orelse
                return error.Fallback;
            if (isNoncharacter(step.cp)) return error.Fallback;
            nchars += 1;
            if (step.cp > maxchar) maxchar = step.cp;
            i += step.len;
        }
        return error.Fallback;
    }

    fn literal(self: *Tiny) TinyError!*PyObject {
        const d = self.doc;
        const start = self.i;
        const text: []const u8 = switch (d[@intCast(start)]) {
            't' => "true",
            'f' => "false",
            else => "null",
        };
        if (start + text.len > self.n) return error.Fallback;
        var k: usize = 0;
        while (k < text.len) : (k += 1) {
            if (d[@intCast(start + k)] != text[k]) return error.Fallback;
        }
        const after = start + text.len;
        if (after < self.n and !isRunEnd(d[@intCast(after)]))
            return error.Fallback;
        self.i = after;
        return switch (d[@intCast(start)]) {
            't' => try dom.newTrue(),
            'f' => try dom.newFalse(),
            else => try dom.newNone(),
        };
    }

    /// The exact scalar path of the single pass, restricted to lexemes that
    /// need no scratch: integers that fit the 64-bit constructors and floats
    /// whose mantissa and power of ten are exact.  Anything else falls back.
    fn number(self: *Tiny) TinyError!*PyObject {
        const d = self.doc;
        const n = self.n;
        const start = self.i;
        var i = start;
        const neg = d[@intCast(start)] == '-';
        if (neg) i += 1;
        if (i >= n) return error.Fallback;
        var mant: u64 = 0;
        var overflow = false;
        var nd: u32 = 0;
        var frac: i32 = 0;
        var is_float = false;

        const c0 = d[@intCast(i)];
        if (c0 == '0') {
            i += 1;
            nd = 1;
        } else if (c0 >= '1' and c0 <= '9') {
            while (i < n and isDigit(d[@intCast(i)])) : (i += 1) {
                const dg: u64 = d[@intCast(i)] - '0';
                if (nd < 19) {
                    mant = mant * 10 + dg;
                } else if (!overflow) {
                    if (mant > (std.math.maxInt(u64) - dg) / 10) {
                        overflow = true;
                    } else {
                        mant = mant * 10 + dg;
                    }
                }
                nd += 1;
            }
        } else {
            return error.Fallback;
        }

        if (i < n and d[@intCast(i)] == '.') {
            is_float = true;
            i += 1;
            if (i >= n or !isDigit(d[@intCast(i)])) return error.Fallback;
            while (i < n and isDigit(d[@intCast(i)])) : (i += 1) {
                const dg: u64 = d[@intCast(i)] - '0';
                if (nd < 19) {
                    mant = mant * 10 + dg;
                } else if (!overflow) {
                    if (mant > (std.math.maxInt(u64) - dg) / 10) {
                        overflow = true;
                    } else {
                        mant = mant * 10 + dg;
                    }
                }
                nd += 1;
                frac += 1;
            }
        }

        var exp: i32 = 0;
        var exp_big = false;
        if (i < n and (d[@intCast(i)] == 'e' or d[@intCast(i)] == 'E')) {
            is_float = true;
            i += 1;
            var esign: i32 = 1;
            if (i < n and (d[@intCast(i)] == '+' or d[@intCast(i)] == '-')) {
                if (d[@intCast(i)] == '-') esign = -1;
                i += 1;
            }
            if (i >= n or !isDigit(d[@intCast(i)])) return error.Fallback;
            var e: i32 = 0;
            while (i < n and isDigit(d[@intCast(i)])) : (i += 1) {
                if (e < 100000) {
                    e = e * 10 + @as(i32, d[@intCast(i)] - '0');
                } else {
                    exp_big = true;
                }
            }
            exp = esign * e;
        }
        if (i < n and !isRunEnd(d[@intCast(i)])) return error.Fallback;
        self.i = i;

        if (is_float) {
            const e10 = exp - frac;
            if (!overflow and !exp_big and nd <= 15 and e10 >= -22 and e10 <= 22) {
                var v: f64 = @floatFromInt(mant);
                if (e10 > 0) {
                    v *= pow10[@intCast(e10)];
                } else if (e10 < 0) {
                    v /= pow10[@intCast(-e10)];
                }
                if (neg) v = -v;
                return try dom.newFloat(v);
            }
            return error.Fallback;
        }
        if (overflow) return error.Fallback;
        if (neg) {
            const limit: u64 = @as(u64, 1) << 63;
            if (mant > limit) return error.Fallback;
            if (mant == limit) return try dom.newSigned(std.math.minInt(i64));
            return try dom.newSigned(-@as(i64, @intCast(mant)));
        }
        if (mant <= std.math.maxInt(i64)) return try dom.newSigned(@intCast(mant));
        return try dom.newUnsigned(mant);
    }
};

/// Build a short document, or return null after unwinding for the single
/// pass.  A construction failure's Python error is cleared with the unwound
/// values, because the single pass will attempt the same work and report the
/// failure itself.
fn materializeTiny(doc: [*]const u8, n: u64) callconv(.c) ?*PyObject {
    // The exported entry owns its precondition: a wider offer from a future
    // caller must not index past the fixed slot arrays.
    if (n > tiny_bound) return null;
    var t = Tiny{ .doc = doc, .n = n };
    return t.run() catch {
        dom.clearError();
        return null;
    };
}

comptime {
    @export(&materializeTiny, .{
        .name = "zigolean_tiny_materialize",
        .linkage = .strong,
        .visibility = .hidden,
    });
}
