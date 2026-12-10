// zigolean_fused_ext.zig -- the fused construction entry point as its own
// translation unit.
//
// The retained paths stage the document into a 64-byte-block position stream
// and then walk that stream.  This module is the single pass instead: it reads
// the document's bytes once, decides every token's extent where it finds it,
// and builds the Python value at that point.  There is no position stream, no
// escape-position list and no classification pass over an already-scanned
// span: a scalar's span is scanned once, by the code that converts it.  The
// retained path's document copy and position stream are gone; the one read it
// still shares is the UTF-8 validator's padded copy, needed only by a document
// holding a high byte.  A non-ASCII string body is read again by the width
// measurement and the compact fill, which CPython's own constructor runs too.
//
// What the retained walk establishes, this module establishes too, with the
// same refusal reason and offset:
//
//   * the document length bound and the leading byte-order mark, before
//     anything else;
//   * the document's UTF-8 validity ahead of any structural verdict, so an
//     invalid byte anywhere refuses at `n` even when the parser stopped
//     earlier for a structural reason (a refused document re-checks the whole
//     document; an accepted one validates after its single pass);
//   * the raw-noncharacter policy over string bodies: a noncharacter's UTF-8
//     encoding always holds `0xB7` or `0xBF`, so only a body with a high byte
//     can hold one, and the staged walk's document-wide trigger scans the
//     same bodies for the same verdicts;
//   * the escape, control-character, surrogate and escaped-noncharacter rules
//     of `llzig_validate_body`, at the escape's own byte;
//   * the grammar's first offending byte for a bad number or literal;
//   * the container state machine's `expected_colon`, `expected_comma`,
//     `unexpected_byte`, `unexpected_end`, `trailing_data` and
//     `depth_exceeded` offsets.
//
// A Python construction failure (the interpreter's integer digit limit, or a
// Python allocation failure) is not a document verdict: it is recorded, the
// value becomes a null placeholder, and scanning continues so a later document
// refusal still wins.  A successful document then surfaces the recorded
// failure.  That is the retained walk's `pending` rule.
//
// The object is built separately from the extension object so the retained
// direct path keeps its own code layout; it is imported by the build backend
// as a root object and is not a package entry point.

const std = @import("std");
const sink = @import("zigolean_sink.zig");
const dom = @import("zigolean_dom.zig");

const PyObject = dom.PyObject;
const Fail = dom.Fail;
const Fused = dom.Fused;

extern fn leanllvm_json_utf8(b: [*]const u8, n: u64, ungated: c_int) u64;
extern fn llzig_body_scan(p: [*]const u8, n: u64, nc: *u64, sur: *u64) c_uint;
extern fn malloc(n: usize) ?*anyopaque;
extern fn free(p: ?*anyopaque) void;

/// `TAPE_INPUT_BOUND`: the retained producer's 30-bit offset bound.
const input_bound: u64 = (1 << 30) - 1;

/// The raw-noncharacter bit `tape_bodyscan.h` reports.
const body_noncharacter: c_uint = 1;

/// One document verdict.  `reason` is 0 on success; otherwise it is a walk
/// reason code and `depth` says the verdict is the depth limit.
const Refusal = struct {
    reason: c_int = 0,
    offset: u64 = 0,
    depth: bool = false,
};

const ScanError = Fail || error{Refused};

fn isWs(c: u8) bool {
    return c == ' ' or c == '\n' or c == '\r' or c == '\t';
}

fn isDigit(c: u8) bool {
    return c >= '0' and c <= '9';
}

/// The bytes that end a scalar run: whitespace, the six structural bytes and
/// the quote.  A scalar token is the run between two of them.
const token_end: [256]bool = blk: {
    var t: [256]bool = @splat(false);
    for ([_]u8{ ' ', '\t', '\n', '\r', '{', '}', '[', ']', ',', ':', '"' }) |c| t[c] = true;
    break :blk t;
};

inline fn isRunEnd(c: u8) bool {
    return token_end[c];
}

fn isNoncharacter(cp: u32) bool {
    return (cp >= 0xFDD0 and cp <= 0xFDEF) or (cp & 0xFFFE) == 0xFFFE;
}

/// The exact powers of ten a decimal's binary scaling can use.  Each is
/// representable, so a product or quotient of two of them with an exact
/// mantissa is the correctly rounded decimal value.
const pow10 = [_]f64{
    1e0,  1e1,  1e2,  1e3,  1e4,  1e5,  1e6,  1e7,
    1e8,  1e9,  1e10, 1e11, 1e12, 1e13, 1e14, 1e15,
    1e16, 1e17, 1e18, 1e19, 1e20, 1e21, 1e22,
};

/// A digit run's bytes and length: `x` holds `v - '0'` per byte (the length
/// bytes' values are 0..9) and `len` counts the leading digit bytes.
const DigitRun = struct {
    x: u64,
    len: u6,
};

inline fn digitRun(v: u64) DigitRun {
    const x = v -% 0x3030303030303030;
    // A digit's byte has a zero high nibble in both `x` and `x + 6`; every
    // other byte sets one. A borrow from a byte below '0' only reaches later
    // bytes, and only after a byte that is already not a digit.
    const h = (x | (x +% 0x0606060606060606)) & 0xF0F0F0F0F0F0F0F0;
    if (h == 0) return .{ .x = x, .len = 8 };
    return .{ .x = x, .len = @intCast(@ctz(h) >> 3) };
}

const pow10u = [_]u64{ 1, 10, 100, 1000, 10000, 100000, 1000000, 10000000, 100000000 };

/// The integer value of the first `len` digits of `x`, for `len` 1..8.
inline fn digitValue(x: u64, len: u6) u64 {
    // Move the run's digits to the eight-byte word's most significant end, so
    // the pairwise multiply-add below reads them as the run's own value; the
    // bytes past the run are masked first because they are not digits.
    const keep: u64 = if (len == 8)
        ~@as(u64, 0)
    else
        (@as(u64, 1) << @as(u6, @intCast(8 * @as(u32, len)))) - 1;
    const shift: u6 = @intCast(8 * (8 - @as(u32, len)) & 63);
    const m = (x & keep) << shift;
    // Pairs first, then two 8-byte-lane multiply-adds pair the four pairs;
    // the product's high half is the eight-digit value.
    const a = m *% 10 +% (m >> 8);
    const lane = 0x000000FF000000FF;
    const t = ((a & lane) *% 0x000F424000000064) +%
        (((a >> 16) & lane) *% 0x0000271000000001);
    return t >> 32;
}

const Parser = struct {
    doc: [*]const u8,
    n: u64,
    i: u64 = 0,
    snk: *Fused,
    /// A string body held a byte with the high bit set; only a string body
    /// can, so this is exactly "the document is not ASCII".
    saw_high: bool = false,
    refusal: Refusal = .{},

    fn fail(self: *Parser, reason: c_int, offset: u64) ScanError {
        self.refusal = .{ .reason = reason, .offset = offset };
        return error.Refused;
    }

    fn failDepth(self: *Parser, offset: u64) ScanError {
        self.refusal = .{ .reason = sink.reason_depth_exceeded, .offset = offset, .depth = true };
        return error.Refused;
    }

    fn skipWs(self: *Parser) void {
        const d = self.doc;
        const n = self.n;
        var i = self.i;
        while (i < n) {
            if (!isWs(d[@intCast(i)])) break;
            i += 1;
        }
        self.i = i;
    }

    fn run(self: *Parser) ScanError!void {
        self.skipWs();
        try self.parseValueHere(0);
        self.skipWs();
        if (self.i < self.n) return self.fail(sink.reason_trailing_data, self.i);
    }

    /// One value at the cursor, which the caller has left at a token start:
    /// the first non-whitespace byte, or the document's end.
    inline fn parseValueHere(self: *Parser, depth: u64) ScanError!void {
        const i = self.i;
        if (i >= self.n) return self.fail(sink.reason_unexpected_byte, i);
        switch (self.doc[@intCast(i)]) {
            '{' => {
                if (depth >= sink.max_depth) return self.failDepth(i);
                return self.parseObject(depth);
            },
            '[' => {
                if (depth >= sink.max_depth) return self.failDepth(i);
                return self.parseArray(depth);
            },
            '"' => return self.parseString(),
            '-', '0'...'9' => return self.parseNumber(),
            't', 'f', 'n' => return self.parseLiteral(),
            else => return self.fail(sink.reason_unexpected_byte, i),
        }
    }

    fn parseArray(self: *Parser, depth: u64) ScanError!void {
        self.i += 1;
        self.skipWs();
        if (self.i < self.n and self.doc[@intCast(self.i)] == ']') {
            // An empty array needs no frame: its length is already known.
            self.i += 1;
            return self.snk.pushBuilt(dom.newEmptyList());
        }
        try self.snk.beginArray();
        while (true) {
            try self.parseValueHere(depth + 1);
            self.skipWs();
            const i = self.i;
            if (i >= self.n) return self.fail(sink.reason_expected_comma, i);
            const c = self.doc[@intCast(i)];
            if (c == ']') {
                self.i = i + 1;
                return self.snk.endArray();
            }
            if (c != ',') return self.fail(sink.reason_expected_comma, i);
            self.i = i + 1;
            self.skipWs();
        }
    }

    fn parseObject(self: *Parser, depth: u64) ScanError!void {
        self.i += 1;
        self.skipWs();
        var i = self.i;
        if (i >= self.n) return self.fail(sink.reason_unexpected_byte, i);
        if (self.doc[@intCast(i)] == '}') {
            // An empty object needs no frame.
            self.i = i + 1;
            return self.snk.pushBuilt(dom.newEmptyDict());
        }
        if (self.doc[@intCast(i)] != '"') return self.fail(sink.reason_unexpected_byte, i);
        try self.snk.beginObject();
        while (true) {
            try self.parseString(); // the key
            self.skipWs();
            i = self.i;
            if (i >= self.n) return self.fail(sink.reason_expected_colon, i);
            if (self.doc[@intCast(i)] != ':') return self.fail(sink.reason_expected_colon, i);
            self.i = i + 1;
            self.skipWs();
            try self.parseValueHere(depth + 1);
            self.skipWs();
            i = self.i;
            if (i >= self.n) return self.fail(sink.reason_expected_comma, i);
            const c = self.doc[@intCast(i)];
            if (c == '}') {
                self.i = i + 1;
                return self.snk.endObject();
            }
            if (c != ',') return self.fail(sink.reason_expected_comma, i);
            self.i = i + 1;
            self.skipWs();
            i = self.i;
            if (i >= self.n) return self.fail(sink.reason_unexpected_byte, i);
            if (self.doc[@intCast(i)] != '"') return self.fail(sink.reason_unexpected_byte, i);
        }
    }

    /// The raw-noncharacter policy: the staged walk runs `tw_body_scan` over a
    /// body after the body's escapes validate, and only when the document
    /// holds a byte a noncharacter's UTF-8 encoding needs.
    fn policyCheck(self: *Parser, body_start: u64, close: u64, body_high: bool) ScanError!void {
        // A noncharacter's UTF-8 encoding always holds 0xB7 or 0xBF, so only
        // a body with a high byte can hold one; scanning the others is a
        // guaranteed no-op the staged walk performs for every body.
        if (!body_high) return;
        var nc: u64 = 0;
        var sur: u64 = 0;
        const found = llzig_body_scan(
            self.doc + @as(usize, @intCast(body_start)),
            close - body_start,
            &nc,
            &sur,
        );
        if ((found & body_noncharacter) != 0)
            return self.fail(sink.reason_noncharacter, body_start + nc);
    }

    /// A code-point window over the scratch, sized to this body's byte
    /// count (a body never decodes to more code points than it has bytes).
    fn codeBuf(self: *Parser, need: usize) Fail![]u32 {
        const bytes = try self.snk.scratch.ensure(need * @sizeOf(u32));
        const p: [*]u32 = @ptrCast(@alignCast(bytes.ptr));
        return p[0..need];
    }

    fn parseString(self: *Parser) ScanError!void {
        const d = self.doc;
        const n = self.n;
        const q = self.i;
        const body_start = q + 1;
        var i = body_start;

        // Skip 32 ordinary bytes at a time: a body byte matters only if it is
        // the closing quote, a backslash, or a control character.  The same
        // loads record the body's high bytes, which decide the string's
        // construction and whether the raw-noncharacter policy must run.
        var hv: @Vector(32, u8) = @splat(0);
        while (i + 32 <= n) {
            const p = d + @as(usize, @intCast(i));
            const v = @as(*align(1) const @Vector(32, u8), @ptrCast(p)).*;
            hv |= v;
            const qm = v == @as(@Vector(32, u8), @splat('"'));
            const bm = v == @as(@Vector(32, u8), @splat('\\'));
            const cm = v < @as(@Vector(32, u8), @splat(0x20));
            const m: u32 = @bitCast(qm | bm | cm);
            if (m == 0) {
                i += 32;
                continue;
            }
            i += @as(u64, @ctz(m));
            break;
        }

        // Byte at a time to the closing quote.  A backslash escapes exactly
        // the byte after it, the parity the staged quote mask uses, so an
        // escaped quote never closes the string.
        var special = false;
        var high = false;
        while (true) {
            if (i >= n) return self.fail(sink.reason_unexpected_end, q);
            const c = d[@intCast(i)];
            if (c == '"') break;
            if (c == '\\') {
                special = true;
                i += 2;
                continue;
            }
            if (c < 0x20) special = true;
            if (c >= 0x80) high = true;
            i += 1;
        }
        const close = i;

        if (!special) {
            if ((@reduce(.Or, hv) & 0x80) != 0) high = true;
            if (high) {
                self.saw_high = true;
                try self.policyCheck(body_start, close, true);
            }
            const len: usize = @intCast(close - body_start);
            const body = d + @as(usize, @intCast(body_start));
            if (high) {
                try self.snk.pushBuilt(dom.newUnicodeFromUtf8(body, len));
            } else {
                try self.snk.pushBuilt(dom.newAsciiString(body, len));
            }
            self.i = close + 1;
            return;
        }

        // An escape or control byte: decode the body into code points.  The
        // escape decoder already knows each code point, so the string is
        // filled from them directly, with no UTF-8 round trip.
        const max_codes: usize = @intCast(close - body_start + 1);
        const codes = try self.codeBuf(max_codes);
        var o: usize = 0;
        var maxchar: u32 = 0;
        var raw_high = false;
        i = body_start;
        while (true) {
            if (i >= n) return self.fail(sink.reason_unexpected_end, q);
            const c = d[@intCast(i)];
            if (c == '"') break;
            if (c < 0x20) return self.fail(sink.reason_control_character, i);
            if (c != '\\') {
                if (c < 0x80) {
                    codes[o] = c;
                    o += 1;
                    i += 1;
                    if (c > maxchar) maxchar = c;
                } else {
                    raw_high = true;
                    const sl = dom.utf8SeqLen(c);
                    if (i + sl > close) {
                        // The sequence would cross the closing quote, which
                        // is not a continuation byte, so the document's UTF-8
                        // is invalid there.  The staged validator reports that
                        // verdict at the document's end, before any structural
                        // one, so no code point is consumed past the body.
                        self.saw_high = true;
                        return self.fail(sink.reason_bad_utf8, n);
                    }
                    const cp = dom.utf8SeqCp(d + @as(usize, @intCast(i)));
                    codes[o] = cp;
                    o += 1;
                    i += sl;
                    if (cp > maxchar) maxchar = cp;
                }
                continue;
            }
            const qpos = i;
            i += 1;
            if (i >= n) return self.fail(sink.reason_unexpected_end, q);
            const e = d[@intCast(i)];
            switch (e) {
                '"' => {
                    codes[o] = '"';
                    o += 1;
                    i += 1;
                },
                '\\' => {
                    codes[o] = '\\';
                    o += 1;
                    i += 1;
                },
                '/' => {
                    codes[o] = '/';
                    o += 1;
                    i += 1;
                },
                'b' => {
                    codes[o] = 0x08;
                    o += 1;
                    i += 1;
                },
                'f' => {
                    codes[o] = 0x0C;
                    o += 1;
                    i += 1;
                },
                'n' => {
                    codes[o] = '\n';
                    o += 1;
                    i += 1;
                },
                'r' => {
                    codes[o] = '\r';
                    o += 1;
                    i += 1;
                },
                't' => {
                    codes[o] = '\t';
                    o += 1;
                    i += 1;
                },
                'u' => {
                    // Four hex digits.  A quote among them closes the body
                    // before the escape completes, which the staged validator
                    // reports at the backslash; reaching the document's end
                    // instead means the string itself was never terminated.
                    var cp: u32 = 0;
                    var t: u64 = 1;
                    while (t <= 4) : (t += 1) {
                        const p = i + t;
                        if (p >= n) return self.fail(sink.reason_unexpected_end, q);
                        const hx: u32 = switch (d[@intCast(p)]) {
                            '0'...'9' => d[@intCast(p)] - '0',
                            'a'...'f' => d[@intCast(p)] - 'a' + 10,
                            'A'...'F' => d[@intCast(p)] - 'A' + 10,
                            else => return self.fail(sink.reason_bad_escape, qpos),
                        };
                        cp = (cp << 4) | hx;
                    }
                    i += 5;
                    if (cp >= 0xD800 and cp <= 0xDBFF) {
                        // A high surrogate is only accepted as the first half
                        // of a pair; anything else before the body's end is
                        // an unpaired surrogate at the first escape.
                        if (i >= n) return self.fail(sink.reason_unexpected_end, q);
                        if (d[@intCast(i)] != '\\') return self.fail(sink.reason_unpaired_surrogate, qpos);
                        if (i + 1 >= n) return self.fail(sink.reason_unexpected_end, q);
                        if (d[@intCast(i + 1)] != 'u') return self.fail(sink.reason_unpaired_surrogate, qpos);
                        var lo: u32 = 0;
                        var lt: u64 = 2;
                        while (lt <= 5) : (lt += 1) {
                            const p = i + lt;
                            if (p >= n) return self.fail(sink.reason_unexpected_end, q);
                            const hx: u32 = switch (d[@intCast(p)]) {
                                '0'...'9' => d[@intCast(p)] - '0',
                                'a'...'f' => d[@intCast(p)] - 'a' + 10,
                                'A'...'F' => d[@intCast(p)] - 'A' + 10,
                                else => return self.fail(sink.reason_unpaired_surrogate, qpos),
                            };
                            lo = (lo << 4) | hx;
                        }
                        if (lo < 0xDC00 or lo > 0xDFFF)
                            return self.fail(sink.reason_unpaired_surrogate, qpos);
                        cp = 0x10000 + ((cp - 0xD800) << 10) + (lo - 0xDC00);
                        i += 6;
                    } else if (cp >= 0xDC00 and cp <= 0xDFFF) {
                        return self.fail(sink.reason_unpaired_surrogate, qpos);
                    }
                    if (isNoncharacter(cp)) return self.fail(sink.reason_noncharacter, qpos);
                    codes[o] = cp;
                    o += 1;
                    if (cp > maxchar) maxchar = cp;
                },
                else => return self.fail(sink.reason_bad_escape, qpos),
            }
        }
        if (raw_high) {
            self.saw_high = true;
            try self.policyCheck(body_start, close, true);
        }
        try self.snk.pushBuilt(dom.newUnicodeFromCodes(codes.ptr, o, maxchar));
        self.i = close + 1;
    }

    inline fn parseLiteral(self: *Parser) ScanError!void {
        const d = self.doc;
        const n = self.n;
        const start = self.i;
        const c0 = d[@intCast(start)];
        const lit: []const u8 = switch (c0) {
            't' => "true",
            'f' => "false",
            else => "null",
        };
        const ln: u64 = lit.len;
        const lit_word: u64 = switch (c0) {
            't' => 0x65757274,
            'f' => 0x65736C6166,
            else => 0x6C6C756E,
        };
        if (start + 8 <= n) {
            // The whole literal as one word; the byte loop stays the refusal
            // path that names the differing offset.
            const w = @as(*align(1) const u64, @ptrCast(d + @as(usize, @intCast(start)))).*;
            const mask: u64 = (@as(u64, 1) << @as(u6, @intCast(8 * ln))) - 1;
            if ((w & mask) != lit_word) {
                var e: u64 = 0;
                while (e < ln) : (e += 1) {
                    if (d[@intCast(start + e)] != lit[@intCast(e)])
                        return self.fail(sink.reason_bad_literal, start + e);
                }
            }
        } else {
            var e: u64 = 0;
            while (e < ln) : (e += 1) {
                if (start + e >= n or d[@intCast(start + e)] != lit[@intCast(e)])
                    return self.fail(sink.reason_bad_literal, start + e);
            }
        }
        const after = start + ln;
        if (after < n and !isRunEnd(d[@intCast(after)]))
            return self.fail(sink.reason_bad_literal, after);
        self.i = after;
        switch (c0) {
            't' => try self.snk.pushBuilt(dom.newTrue()),
            'f' => try self.snk.pushBuilt(dom.newFalse()),
            else => try self.snk.pushBuilt(dom.newNone()),
        }
    }

    inline fn parseNumber(self: *Parser) ScanError!void {
        const d = self.doc;
        const n = self.n;
        const start = self.i;
        var i = start;
        const neg = d[@intCast(start)] == '-';
        if (neg) i += 1;
        var mant: u64 = 0;
        var overflow = false;
        var nd: u32 = 0;
        var frac: i32 = 0;
        var is_float = false;

        // One left-to-right grammar pass that also accumulates the exact
        // digit string, so a lexeme's bytes are read once.
        if (i >= n) return self.fail(sink.reason_bad_number, i);
        const c0 = d[@intCast(i)];
        if (c0 == '0') {
            i += 1;
            nd = 1;
        } else if (c0 >= '1' and c0 <= '9') {
            // The run's digits in eight-byte windows.  A window ends the run
            // when its first non-digit byte arrives, so a five-digit lexeme is
            // one load and one constant divide rather than five serial
            // multiply-adds.
            while (i + 8 <= n) {
                const v = @as(*align(1) const u64, @ptrCast(d + @as(usize, @intCast(i)))).*;
                const dr = digitRun(v);
                if (dr.len == 0) break;
                const value = digitValue(dr.x, dr.len);
                if (nd == 0) {
                    mant = value;
                } else if (!overflow) {
                    const scale = pow10u[dr.len];
                    if (mant > (std.math.maxInt(u64) - value) / scale) {
                        overflow = true;
                    } else {
                        mant = mant * scale + value;
                    }
                }
                nd += dr.len;
                i += dr.len;
                if (dr.len < 8) break;
            }
            while (i < n) {
                const ch = d[@intCast(i)];
                if (!isDigit(ch)) break;
                const dg: u64 = ch - '0';
                if (nd < 19) {
                    // Nineteen digits are below 2^64, so this cannot overflow.
                    mant = mant * 10 + dg;
                } else if (!overflow) {
                    if (mant > (std.math.maxInt(u64) - dg) / 10) {
                        overflow = true;
                    } else {
                        mant = mant * 10 + dg;
                    }
                }
                nd += 1;
                i += 1;
            }
        } else {
            return self.fail(sink.reason_bad_number, i);
        }
        if (i < n and d[@intCast(i)] == '.') {
            is_float = true;
            i += 1;
            if (i >= n or !isDigit(d[@intCast(i)]))
                return self.fail(sink.reason_bad_number, i);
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
            if (i >= n or !isDigit(d[@intCast(i)]))
                return self.fail(sink.reason_bad_number, i);
            var e: i32 = 0;
            while (i < n and isDigit(d[@intCast(i)])) : (i += 1) {
                if (e < 100000) {
                    e = e * 10 + @as(i32, d[@intCast(i)] - '0');
                } else {
                    exp_big = true;
                }
            }
            exp = if (exp_big) 0 else esign * e;
        }
        // The lexeme ends where the token run ends; any other byte here is
        // the grammar's first offending byte.
        if (i < n and !isRunEnd(d[@intCast(i)]))
            return self.fail(sink.reason_bad_number, i);
        const len: usize = @intCast(i - start);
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
                try self.snk.pushBuilt(dom.newFloat(v));
            } else {
                try self.snk.pushBuilt(dom.newFloatLexeme(d, start, len, &self.snk.scratch));
            }
            return;
        }
        if (overflow) {
            try self.snk.pushBuilt(dom.newBigInt(d, start, len, &self.snk.scratch));
            return;
        }
        if (neg) {
            const limit: u64 = @as(u64, 1) << 63;
            if (mant > limit) {
                try self.snk.pushBuilt(dom.newBigInt(d, start, len, &self.snk.scratch));
            } else if (mant == limit) {
                try self.snk.pushBuilt(dom.newSigned(std.math.minInt(i64)));
            } else {
                try self.snk.pushBuilt(dom.newSigned(-@as(i64, @intCast(mant))));
            }
            return;
        }
        // The interpreter's cached small integers are reached through the
        // signed constructor; the unsigned one is only needed past 2^63.
        if (mant <= std.math.maxInt(i64)) {
            try self.snk.pushBuilt(dom.newSigned(@intCast(mant)));
        } else {
            try self.snk.pushBuilt(dom.newUnsigned(mant));
        }
    }
};

/// A whole-document ASCII test.  The staged walk learns this from the lanes it
/// already loads; here it is one vector read of the document, and it decides
/// whether a string body needs the UTF-8 decoder at all.
fn isAscii(doc: [*]const u8, n: u64) bool {
    var i: u64 = 0;
    var acc: @Vector(32, u8) = @splat(0);
    while (i + 32 <= n) : (i += 32) {
        const p = doc + @as(usize, @intCast(i));
        const v = @as(*align(1) const @Vector(32, u8), @ptrCast(p)).*;
        acc |= v;
    }
    if ((@reduce(.Or, acc) & 0x80) != 0) return false;
    while (i < n) : (i += 1) {
        if ((doc[@intCast(i)] & 0x80) != 0) return false;
    }
    return true;
}

/// `leanllvm_json_utf8` reads three bytes before its body and whole 64-byte
/// blocks through the end, so a non-ASCII document is copied into the padded
/// shape it expects.  ASCII documents never reach here.
fn validUtf8(doc: [*]const u8, n: u64) Fail!bool {
    const before: usize = 3;
    const after: usize = 64;
    const len: usize = @intCast(n);
    const total = before + len + after;
    const raw = malloc(total) orelse return error.NoMemory;
    defer free(raw);
    const mem: [*]u8 = @ptrCast(raw);
    @memset(mem[0..before], 0);
    @memset(mem[before + len .. total], 0);
    @memcpy(mem[before .. before + len], doc[0..len]);
    const win = mem + before;
    if (leanllvm_json_utf8(win, n, 0) != 0) return false;
    return sink.utf8TailComplete(win, n);
}

/// Decode one document in a single pass.  A document refusal leaves the
/// `Outcome` fields as this frame set them; an internal failure is reported
/// through the `fail_*` statuses `zigolean_sink.zig` defines.
fn materializeInner(doc: [*]const u8, n: u64, out: *sink.Outcome) Fail!?*PyObject {
    out.status = sink.status_ok;
    out.reason = 0;
    out.offset = 0;

    if (n > sink.max_input or n > input_bound) {
        out.status = sink.status_input_too_long;
        out.offset = n;
        return null;
    }
    if (n >= 3 and doc[0] == 0xEF and doc[1] == 0xBB and doc[2] == 0xBF) {
        out.status = sink.status_invalid;
        out.reason = sink.reject_byte_order_mark;
        return null;
    }

    var snk = Fused.init();
    defer snk.deinit();
    var parser = Parser{ .doc = doc, .n = n, .snk = &snk };

    parser.run() catch |e| switch (e) {
        error.Refused => {
            // A document verdict about UTF-8 precedes every structural one:
            // the parser may have stopped before the invalid byte, so a
            // refusal re-checks the whole document.
            if (parser.saw_high or !isAscii(doc, n)) {
                if (!try validUtf8(doc, n)) {
                    out.status = sink.status_invalid;
                    out.reason = sink.reason_bad_utf8;
                    out.offset = n;
                    return null;
                }
            }
            if (parser.refusal.depth) {
                out.status = sink.status_depth_exceeded;
                out.offset = parser.refusal.offset;
            } else {
                out.status = sink.status_invalid;
                out.reason = sink.rejectOf(parser.refusal.reason);
                out.offset = parser.refusal.offset;
            }
            return null;
        },
        error.PyError => return error.PyError,
        error.NoMemory => return error.NoMemory,
        error.BadTape => return error.BadTape,
    };
    // A string body is the only place a high byte can appear, so this is the
    // document's UTF-8 check, run once after the single pass.
    if (parser.saw_high and !try validUtf8(doc, n)) {
        out.status = sink.status_invalid;
        out.reason = sink.reason_bad_utf8;
        out.offset = n;
        return null;
    }
    return try snk.finishValue();
}

fn materialize(doc: [*]const u8, n: u64, out: *sink.Outcome) callconv(.c) ?*PyObject {
    return materializeInner(doc, n, out) catch |e| {
        out.status = switch (e) {
            error.NoMemory => sink.fail_no_memory,
            error.BadTape => sink.fail_bad_tape,
            error.PyError => sink.fail_py_error,
        };
        out.reason = 0;
        out.offset = 0;
        return null;
    };
}

comptime {
    // Hidden: the extension links the call statically, and the symbol stays out
    // of the dynamic table so the retained module's PLT layout is unchanged.
    @export(&materialize, .{
        .name = "zigolean_fused_materialize",
        .linkage = .strong,
        .visibility = .hidden,
    });
}
