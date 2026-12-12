// zigolean_dumps.zig -- strict JSON text production.
//
// The encoder writes the text of one JSON value and owns its output buffer;
// it knows nothing about CPython.  The adapter in `zigolean_json_ext.zig`
// walks Python objects and calls these entry points, and the caller frees the
// buffer with `Encoder.deinit`.
//
// A document that fits `Buffer.inline_cap` never allocates: the bytes live on
// the caller's stack and the only copy is the one into the returned `bytes`.
// A larger document grows onto the heap by allocating a new span, copying the
// bytes already written, and freeing the old span.  It never uses `realloc` or
// a general allocator: the extension's dynamic surface is audited, and
// `malloc`/`free` are the only allocation symbols it may name.

const std = @import("std");

extern fn malloc(n: usize) ?*anyopaque;
extern fn free(p: ?*anyopaque) void;

/// The decoder's own nesting limit (`zigolean_sink.zig`): a 1025th open
/// container is refused, so an encoded document round-trips through `loads`.
pub const max_depth: usize = 1024;

pub const EncodeError = error{
    NoMemory,
    UnsupportedType,
    NonStringKey,
    NonStringKeyType,
    IntKeyRange,
    StrictInteger,
    CircularReference,
    DepthExceeded,
    NonFiniteFloat,
    UnbalancedContainer,
    DefaultRecursionLimit,
    TimeTzinfoSet,
};

/// The option bits the encoder acts on.  The values are orjson's public
/// `OPT_*` values, so a caller can pass the same integer to either library.
pub const opt_indent_2: u64 = 1;
pub const opt_non_str_keys: u64 = 4;
pub const opt_sort_keys: u64 = 32;
pub const opt_strict_integer: u64 = 64;
pub const opt_append_newline: u64 = 1024;

/// The flags a `dumps` call sets, decoded once at the adapter boundary.
pub const Options = struct {
    indent_2: bool = false,
    non_str_keys: bool = false,
    sort_keys: bool = false,
    strict_integer: bool = false,
    append_newline: bool = false,

    pub fn fromBits(bits: u64) Options {
        return .{
            .indent_2 = bits & opt_indent_2 != 0,
            .non_str_keys = bits & opt_non_str_keys != 0,
            .sort_keys = bits & opt_sort_keys != 0,
            .strict_integer = bits & opt_strict_integer != 0,
            .append_newline = bits & opt_append_newline != 0,
        };
    }
};

// ---------------------------------------------------------------------------
// Output buffer.
// ---------------------------------------------------------------------------

pub const Buffer = struct {
    const inline_cap = 512;

    /// The shortest decimal that round-trips need not be the shortest *text*
    /// for the floats an interpreter hands out most often: a value that is an
    /// integer divided by a power of ten.  `writeShortFloat` finds such a form
    /// and writes it; a value with no such form within ten decimal places is
    /// left to the general renderer.
    pub fn appendShortFloat(self: *Buffer, value: f64) EncodeError!bool {
        try self.ensure(max_short_float);
        const len = writeShortFloat(self.base() + self.len, value) orelse return false;
        self.len += len;
        return true;
    }

    storage: [inline_cap]u8 = undefined,
    heap: ?[*]u8 = null,
    len: usize = 0,
    cap: usize = inline_cap,

    inline fn base(self: *Buffer) [*]u8 {
        return self.heap orelse @as([*]u8, @ptrCast(&self.storage));
    }

    inline fn baseConst(self: *const Buffer) [*]const u8 {
        return self.heap orelse @as([*]const u8, @ptrCast(&self.storage));
    }

    pub fn bytes(self: *const Buffer) []const u8 {
        if (self.len == 0) return "";
        return self.baseConst()[0..self.len];
    }

    /// Leave at least `extra` more bytes writable, doubling the capacity
    /// until the request fits.  Overflow is an allocation failure.
    inline fn ensure(self: *Buffer, extra: usize) EncodeError!void {
        const need = std.math.add(usize, self.len, extra) catch return error.NoMemory;
        if (need <= self.cap) return;
        // A document that outgrows the inline span starts at a page and then
        // quadruples: the copies before the final span are a fraction of the
        // text, where doubling would copy it twice over.
        var new_cap: usize = @max(self.cap, 8192);
        while (new_cap < need) new_cap = std.math.mul(usize, new_cap, 4) catch return error.NoMemory;
        const raw = malloc(new_cap) orelse return error.NoMemory;
        const new: [*]u8 = @ptrCast(raw);
        copyBytes(new[0..self.len], self.baseConst()[0..self.len]);
        if (self.heap) |old| free(old);
        self.heap = new;
        self.cap = new_cap;
    }

    pub inline fn appendByte(self: *Buffer, b: u8) EncodeError!void {
        if (self.len >= self.cap) try self.ensure(1);
        self.base()[self.len] = b;
        self.len += 1;
    }

    pub inline fn appendSlice(self: *Buffer, s: []const u8) EncodeError!void {
        if (s.len == 0) return;
        if (s.len > self.cap - self.len) try self.ensure(s.len);
        copyBytes(self.base()[self.len..][0..s.len], s);
        self.len += s.len;
    }

    /// Append the decimal spelling of one `u64` magnitude, with an optional
    /// minus sign.  The digits are written forward from a count computed up
    /// front, so no temporary buffer is copied.
    pub inline fn appendInt(self: *Buffer, negative: bool, magnitude: u64) EncodeError!void {
        const total = digitCount(negative, magnitude);
        try self.ensure(total);
        self.len += writeDigits(self.base() + self.len, negative, magnitude);
    }

    /// Re-initialise in place.  Assigning a `Buffer` literal would copy the
    /// whole inline span, so callers that keep the buffer on the stack reset
    /// the three live fields instead.
    pub fn reset(self: *Buffer) void {
        self.heap = null;
        self.len = 0;
        self.cap = inline_cap;
    }

    pub fn deinit(self: *Buffer) void {
        if (self.heap) |p| free(p);
        self.heap = null;
        self.len = 0;
        self.cap = inline_cap;
    }
};

/// The most bytes `writeShortFloat` can produce: sign, sixteen mantissa
/// digits, `e-`, and one exponent digit.  The cursor reserves this much for
/// either float form before choosing one.
const max_short_float = 32;

/// Room reserved before a scalar item: comma, sign, twenty digits, and the
/// float form's margin.
pub const scalar_room = 64;

/// Room for the text of one non-`str` object key: a signed 64-bit integer
/// needs twenty bytes, a float's scientific spelling at most twenty-four,
/// and the canonical `uuid.UUID` text is thirty-six.
pub const key_text_cap = 40;

/// `2^53 - 1`, the largest integer `OPT_STRICT_INTEGER` admits.
pub const max_strict_integer: u64 = 9007199254740991;

/// Total bytes of the decimal spelling of one `u64` magnitude, sign included.
inline fn digitCount(negative: bool, magnitude: u64) usize {
    return decimalDigitCount(magnitude) + @intFromBool(negative);
}

/// Write `magnitude` as decimal text, with an optional minus sign, into
/// `out`, and return the bytes written.  A non-`str` object key uses this.
pub fn writeIntText(out: *[key_text_cap]u8, negative: bool, magnitude: u64) []const u8 {
    return out[0..writeDigits(out, negative, magnitude)];
}

/// Whether a decimal spelling is within `OPT_STRICT_INTEGER`'s bound.
pub fn decimalWithin53(text: []const u8) bool {
    const body = if (text.len > 0 and text[0] == '-') text[1..] else text;
    const limit = "9007199254740991";
    if (body.len != limit.len) return body.len < limit.len;
    return std.mem.order(u8, body, limit) != .gt;
}

/// Whether a decimal spelling is within the 64-bit range that
/// `OPT_NON_STR_KEYS` admits for an integer key: `[-2^63, 2^64 - 1]`, the
/// same asymmetric range orjson accepts.
pub fn decimalWithin64(text: []const u8, negative: bool) bool {
    const body = if (text.len > 0 and text[0] == '-') text[1..] else text;
    const limit = if (negative) "9223372036854775808" else "18446744073709551615";
    if (body.len != limit.len) return body.len < limit.len;
    return std.mem.order(u8, body, limit) != .gt;
}

/// The key text of a float under `OPT_NON_STR_KEYS`.  orjson writes the
/// shortest round-trip digits positionally while the decimal exponent is in
/// `[-5, 16)` and scientifically outside it, with an explicit sign on a
/// positive exponent and a trailing `.0` on an integer-valued positional
/// form.  A non-finite value is the key `null`, which is what orjson writes.
pub fn keyFloatText(out: *[key_text_cap]u8, value: f64) EncodeError![]const u8 {
    if (!std.math.isFinite(value)) return "null";
    var sci_buf: [64]u8 = undefined;
    const sci = std.fmt.float.render(&sci_buf, value, .{ .mode = .scientific }) catch
        return error.NoMemory;
    var w: usize = 0;
    var i: usize = 0;
    if (sci[0] == '-') {
        out[w] = '-';
        w += 1;
        i = 1;
    }
    var e_pos = i;
    while (sci[e_pos] != 'e') : (e_pos += 1) {}
    const exp = std.fmt.parseInt(i32, sci[e_pos + 1 ..], 10) catch return error.NoMemory;

    var digits: [24]u8 = undefined;
    var nd: usize = 0;
    for (sci[i..e_pos]) |ch| {
        if (ch == '.') continue;
        digits[nd] = ch;
        nd += 1;
    }

    if (exp >= -5 and exp < 16) {
        if (exp < 0) {
            out[w] = '0';
            out[w + 1] = '.';
            w += 2;
            var zeros: i32 = -exp - 1;
            while (zeros > 0) : (zeros -= 1) {
                out[w] = '0';
                w += 1;
            }
            @memcpy(out[w..][0..nd], digits[0..nd]);
            w += nd;
        } else {
            const int_len: usize = @intCast(exp + 1);
            if (nd <= int_len) {
                @memcpy(out[w..][0..nd], digits[0..nd]);
                w += nd;
                var zeros = int_len - nd;
                while (zeros > 0) : (zeros -= 1) {
                    out[w] = '0';
                    w += 1;
                }
                out[w] = '.';
                out[w + 1] = '0';
                w += 2;
            } else {
                @memcpy(out[w..][0..int_len], digits[0..int_len]);
                w += int_len;
                out[w] = '.';
                w += 1;
                const rest = nd - int_len;
                @memcpy(out[w..][0..rest], digits[int_len..nd]);
                w += rest;
            }
        }
    } else {
        out[w] = digits[0];
        w += 1;
        if (nd > 1) {
            out[w] = '.';
            w += 1;
            @memcpy(out[w..][0..nd - 1], digits[1..nd]);
            w += nd - 1;
        }
        out[w] = 'e';
        w += 1;
        if (exp < 0) {
            out[w] = '-';
        } else {
            out[w] = '+';
        }
        w += 1;
        const magnitude: u32 = if (exp < 0) @intCast(-@as(i64, exp)) else @intCast(exp);
        var num_buf: [8]u8 = undefined;
        const num = std.fmt.bufPrint(&num_buf, "{d}", .{magnitude}) catch return error.NoMemory;
        @memcpy(out[w..][0..num.len], num);
        w += num.len;
    }
    return out[0..w];
}

/// Write the decimal spelling of `magnitude`, with an optional minus sign,
/// starting at `p`, and return the byte count.  The digit count is known up
/// front, so the digits are written in place with no temporary buffer.
inline fn writeDigits(p_in: [*]u8, negative: bool, magnitude: u64) usize {
    var p = p_in;
    if (negative) {
        p[0] = '-';
        p += 1;
    }
    const count = decimalDigitCount(magnitude);
    var x = magnitude;
    var i = count;
    while (i >= 2) {
        i -= 2;
        const pair = std.fmt.digits2(@intCast(x % 100));
        x /= 100;
        p[i] = pair[0];
        p[i + 1] = pair[1];
    }
    if (i == 1) p[0] = '0' + @as(u8, @intCast(x));
    return count + @intFromBool(negative);
}

/// `10^k` is an exact `f64` for every `k` here.
const pow10_f64 = [16]f64{
    1e0,  1e1,  1e2,  1e3,  1e4,  1e5,  1e6,  1e7,
    1e8,  1e9,  1e10, 1e11, 1e12, 1e13, 1e14, 1e15,
};

/// Write `value` as the shortest round-tripping mantissa/exponent form when
/// it is an integer divided by a power of ten: `m / 10^k` is checked against
/// `value` itself, and the accepted form is `me-k`.  The division is the
/// round-trip check, so the text always parses back to the same `f64`.
/// Returns null when no form within ten decimal places applies.
fn writeShortFloat(p: [*]u8, value: f64) ?usize {
    const negative = std.math.signbit(value);
    const abs = @abs(value);
    if (abs == 0) {
        if (negative) {
            p[0] = '-';
            p[1] = '0';
            p[2] = 'e';
            p[3] = '0';
            return 4;
        }
        p[0] = '0';
        p[1] = 'e';
        p[2] = '0';
        return 3;
    }
    // Below 1e-9 or at/above 1e15 a ten-place mantissa is not an exact
    // `f64`, so the search cannot succeed.
    if (abs < 1e-9 or abs >= 1e15) return null;
    var k: usize = 0;
    while (k <= 9) : (k += 1) {
        const scaled = abs * pow10_f64[k];
        const rounded = @round(scaled);
        if (rounded >= 1.0 and rounded <= 9007199254740992.0) {
            const m: u64 = @intFromFloat(rounded);
            if (@as(f64, @floatFromInt(m)) / pow10_f64[k] == abs) {
                var q = p + writeDigits(p, negative, m);
                q[0] = 'e';
                q += 1;
                if (k == 0) {
                    q[0] = '0';
                    q += 1;
                } else {
                    q[0] = '-';
                    q += 1;
                    q += writeDigits(q, false, k);
                }
                return @intFromPtr(q) - @intFromPtr(p);
            }
        }
    }
    return null;
}

/// A write head into a `Buffer`.  The bytes between `p` and `end` are free:
/// a container writes its whole run of items through one cursor, so the
/// buffer's `len` is not reloaded and stored for every separator and digit.
/// `sync` hands the bytes written back to the buffer, and `refill` re-acquires
/// the head after a `sync` and any growth.
pub const Cursor = struct {
    buf: *Buffer,
    p: [*]u8,
    end: [*]u8,

    pub inline fn init(buf: *Buffer) Cursor {
        return .{ .buf = buf, .p = buf.base() + buf.len, .end = buf.base() + buf.cap };
    }

    pub inline fn room(self: *const Cursor) usize {
        return @intFromPtr(self.end) - @intFromPtr(self.p);
    }

    /// Record the bytes written so far as the buffer's length.
    pub inline fn sync(self: *Cursor) void {
        self.buf.len = @intFromPtr(self.p) - @intFromPtr(self.buf.baseConst());
    }

    /// Re-acquire the head from the buffer after a call that wrote through the
    /// buffer directly, which may have moved the storage.  The stale pointer
    /// is never read.
    pub inline fn reacquire(self: *Cursor) void {
        self.p = self.buf.base() + self.buf.len;
        self.end = self.buf.base() + self.buf.cap;
    }

    /// Leave at least `want` bytes free, growing the buffer if it must.
    pub fn refill(self: *Cursor, want: usize) EncodeError!void {
        self.sync();
        if (self.buf.cap - self.buf.len < want) try self.buf.ensure(want);
        self.p = self.buf.base() + self.buf.len;
        self.end = self.buf.base() + self.buf.cap;
    }

    pub inline fn putByte(self: *Cursor, b: u8) EncodeError!void {
        if (self.p == self.end) try self.refill(16);
        self.p[0] = b;
        self.p += 1;
    }

    /// Start a pretty-printed item: a newline and `width` spaces.
    pub fn putNewlineIndent(self: *Cursor, width: usize) EncodeError!void {
        try self.putByte('\n');
        var left = width;
        while (left != 0) {
            if (self.room() == 0) try self.refill(@min(left, 256));
            const chunk = @min(left, self.room());
            @memset(self.p[0..chunk], ' ');
            self.p += chunk;
            left -= chunk;
        }
    }

    /// Append `s` whole.  A caller that writes one scalar after another
    /// reserves room once and uses `putUnchecked`.
    pub fn appendBytes(self: *Cursor, s: []const u8) EncodeError!void {
        if (s.len == 0) return;
        if (s.len > self.room()) try self.refill(s.len);
        copyBytes(self.p[0..s.len], s);
        self.p += s.len;
    }

    /// Append `s`, which the caller has already made room for.
    pub inline fn putUnchecked(self: *Cursor, s: []const u8) void {
        copyBytes(self.p[0..s.len], s);
        self.p += s.len;
    }

    /// The scalar writers below assume the caller reserved room for a whole
    /// scalar (at least `scalar_room` bytes); they write without a capacity
    /// test.  `putFloatUnchecked` falls back to the checked path when the
    /// value needs the general renderer.
    pub inline fn putIntUnchecked(self: *Cursor, negative: bool, magnitude: u64) void {
        self.p += writeDigits(self.p, negative, magnitude);
    }

    pub inline fn putBoolUnchecked(self: *Cursor, value: bool) void {
        self.putUnchecked(if (value) "true" else "false");
    }

    pub inline fn putNullUnchecked(self: *Cursor) void {
        self.putUnchecked("null");
    }

    pub fn putFloatUnchecked(self: *Cursor, value: f64) EncodeError!void {
        if (!std.math.isFinite(value)) return error.NonFiniteFloat;
        if (writeShortFloat(self.p, value)) |len| {
            self.p += len;
            return;
        }
        try self.putFloat(value);
    }

    /// Float text for a scalar whose room was reserved by the caller.
    pub fn putFloat(self: *Cursor, value: f64) EncodeError!void {
        if (!std.math.isFinite(value)) return error.NonFiniteFloat;
        if (self.room() < max_short_float) try self.refill(max_short_float);
        if (writeShortFloat(self.p, value)) |len| {
            self.p += len;
            return;
        }
        var tmp: [64]u8 = undefined;
        const text = std.fmt.float.render(&tmp, value, .{ .mode = .scientific }) catch
            return error.NoMemory;
        try self.appendBytes(text);
    }

    /// String body with the minimal escapes, written through the cursor.
    pub fn putString(self: *Cursor, value: []const u8) EncodeError!void {
        try self.putByte('"');
        var i: usize = 0;
        var run: usize = 0;
        while (i + 16 <= value.len) {
            const block: @Vector(16, u8) = value[i..][0..16].*;
            var mask = specialMask(block);
            if (mask == 0) {
                i += 16;
                continue;
            }
            const end = i + 16;
            while (mask != 0) {
                const pos = i + @as(usize, @ctz(mask));
                if (pos > run) try self.appendBytes(value[run..pos]);
                try self.putEscape(value[pos]);
                run = pos + 1;
                mask &= mask - 1;
            }
            i = end;
        }
        while (i + 8 <= value.len) {
            const word: u64 = @bitCast(value[i..][0..8].*);
            if (cleanWord(word)) {
                i += 8;
                continue;
            }
            const end = i + 8;
            try self.scanEscapes(value, &i, end, &run);
        }
        try self.scanEscapes(value, &i, value.len, &run);
        if (run < value.len) try self.appendBytes(value[run..]);
        try self.putByte('"');
    }

    /// An object key: quote, escaped body, quote, and the separating colon,
    /// with one scan of the body.
    pub fn putKey(self: *Cursor, value: []const u8) EncodeError!void {
        try self.putByte('"');
        var i: usize = 0;
        var run: usize = 0;
        while (i + 16 <= value.len) {
            const block: @Vector(16, u8) = value[i..][0..16].*;
            var mask = specialMask(block);
            if (mask == 0) {
                i += 16;
                continue;
            }
            const end = i + 16;
            while (mask != 0) {
                const pos = i + @as(usize, @ctz(mask));
                if (pos > run) try self.appendBytes(value[run..pos]);
                try self.putEscape(value[pos]);
                run = pos + 1;
                mask &= mask - 1;
            }
            i = end;
        }
        while (i + 8 <= value.len) {
            const word: u64 = @bitCast(value[i..][0..8].*);
            if (cleanWord(word)) {
                i += 8;
                continue;
            }
            const end = i + 8;
            try self.scanEscapes(value, &i, end, &run);
        }
        try self.scanEscapes(value, &i, value.len, &run);
        if (run < value.len) try self.appendBytes(value[run..]);
        try self.putByte('"');
        try self.putByte(':');
    }

    inline fn scanEscapes(
        self: *Cursor,
        value: []const u8,
        start: *usize,
        end: usize,
        run: *usize,
    ) EncodeError!void {
        var i = start.*;
        while (i < end) : (i += 1) {
            const b = value[i];
            if (needsEscape(b)) {
                if (i > run.*) try self.appendBytes(value[run.*..i]);
                try self.putEscape(b);
                run.* = i + 1;
            }
        }
        start.* = i;
    }

    inline fn putEscape(self: *Cursor, b: u8) EncodeError!void {
        if (self.room() < 6) try self.refill(16);
        switch (b) {
            '"' => self.putUnchecked("\\\""),
            '\\' => self.putUnchecked("\\\\"),
            0x08 => self.putUnchecked("\\b"),
            0x0c => self.putUnchecked("\\f"),
            '\n' => self.putUnchecked("\\n"),
            '\r' => self.putUnchecked("\\r"),
            '\t' => self.putUnchecked("\\t"),
            else => {
                const esc = [6]u8{ '\\', 'u', '0', '0', hex[b >> 4], hex[b & 0xf] };
                self.putUnchecked(&esc);
            },
        }
    }
};

// ---------------------------------------------------------------------------
// Cycle and depth guard.
// ---------------------------------------------------------------------------

/// The identities of the containers currently open, outermost first.  A
/// container may not appear twice, and the stack may not exceed `max_depth`.
pub const Guard = struct {
    ids: [max_depth]usize = undefined,
    depth: usize = 0,

    pub fn reset(self: *Guard) void {
        self.depth = 0;
    }

    pub fn push(self: *Guard, id: *const anyopaque) EncodeError!void {
        if (self.depth >= max_depth) return error.DepthExceeded;
        const key = @intFromPtr(id);
        // Two open containers per iteration: a deep document scans half as
        // many steps, and shallow ones fall through to the scalar tail.
        var i: usize = 0;
        while (i + 2 <= self.depth) : (i += 2) {
            const pair: @Vector(2, usize) = .{ self.ids[i], self.ids[i + 1] };
            if (@reduce(.Or, pair == @as(@Vector(2, usize), @splat(key)))) {
                return error.CircularReference;
            }
        }
        while (i < self.depth) : (i += 1) {
            if (self.ids[i] == key) return error.CircularReference;
        }
        self.ids[self.depth] = key;
        self.depth += 1;
    }

    pub fn pop(self: *Guard) void {
        if (self.depth > 0) self.depth -= 1;
    }
};

// ---------------------------------------------------------------------------
// Scalar text.
// ---------------------------------------------------------------------------

const hex = "0123456789abcdef";

/// Copy `src` to `dst` without naming the C library's `memcpy`: the
/// extension's dynamic surface is audited, and only `malloc` and `free` may
/// be unresolved outside CPython's own API.
inline fn copyBytes(dst: []u8, src: []const u8) void {
    var i: usize = 0;
    while (i + 16 <= src.len) : (i += 16) {
        const block: [16]u8 = src[i..][0..16].*;
        dst[i..][0..16].* = block;
    }
    while (i + 8 <= src.len) : (i += 8) {
        const word: [8]u8 = src[i..][0..8].*;
        dst[i..][0..8].* = word;
    }
    while (i + 4 <= src.len) : (i += 4) {
        const word: [4]u8 = src[i..][0..4].*;
        dst[i..][0..4].* = word;
    }
    while (i < src.len) : (i += 1) dst[i] = src[i];
}

const pow10 = [20]u64{
    1,
    10,
    100,
    1000,
    10000,
    100000,
    1000000,
    10000000,
    100000000,
    1000000000,
    10000000000,
    100000000000,
    1000000000000,
    10000000000000,
    100000000000000,
    1000000000000000,
    10000000000000000,
    100000000000000000,
    1000000000000000000,
    10000000000000000000,
};

/// Decimal digit count of a `u64`: a base-2 logarithm scaled by log10(2)
/// gives a guess that one comparison against a power of ten corrects.
inline fn decimalDigitCount(v: u64) usize {
    const log2v: u32 = 63 - @clz(v | 1);
    var d: usize = @intCast((log2v * 1233) >> 12);
    if (v >= pow10[d + 1]) d += 1;
    return d + 1;
}

/// An 8-byte block that contains no byte needing an escape.  Each comparison
/// is the usual byte-wise "has a byte below / equal to" bit trick, so a short
/// string is screened eight bytes at a time instead of byte by byte.
inline fn cleanWord(word: u64) bool {
    const low = word -% @as(u64, 0x2020202020202020);
    const below_32 = low & ~word & @as(u64, 0x8080808080808080);
    const quote = word ^ @as(u64, 0x2222222222222222);
    const has_quote = (quote -% @as(u64, 0x0101010101010101)) & ~quote & @as(u64, 0x8080808080808080);
    const slash = word ^ @as(u64, 0x5c5c5c5c5c5c5c5c);
    const has_slash = (slash -% @as(u64, 0x0101010101010101)) & ~slash & @as(u64, 0x8080808080808080);
    return (below_32 | has_quote | has_slash) == 0;
}

/// Bit `n` is set when byte `n` of the block needs an escape.
inline fn specialMask(block: @Vector(16, u8)) u16 {
    const control = block < @as(@Vector(16, u8), @splat(0x20));
    const quote = block == @as(@Vector(16, u8), @splat('"'));
    const backslash = block == @as(@Vector(16, u8), @splat('\\'));
    return @bitCast(control | quote | backslash);
}

inline fn needsEscape(b: u8) bool {
    return b < 0x20 or b == '"' or b == '\\';
}

// ---------------------------------------------------------------------------
// Encoder.
// ---------------------------------------------------------------------------

const ContainerKind = enum { array, object };

pub const Encoder = struct {
    buf: Buffer = .{},
    guard: Guard = .{},
    kinds: [max_depth]ContainerKind = undefined,
    /// Whether the open container at the same depth has written an item.
    has_items: [max_depth]bool = undefined,
    opts: Options = .{},

    pub fn deinit(self: *Encoder) void {
        self.buf.deinit();
    }

    fn open(self: *Encoder, id: *const anyopaque, kind: ContainerKind) EncodeError!void {
        try self.guard.push(id);
        self.kinds[self.guard.depth - 1] = kind;
        self.has_items[self.guard.depth - 1] = false;
    }

    inline fn top(self: *Encoder, kind: ContainerKind) EncodeError!usize {
        if (self.guard.depth == 0) return error.UnbalancedContainer;
        const depth = self.guard.depth - 1;
        if (self.kinds[depth] != kind) return error.UnbalancedContainer;
        return depth;
    }

    /// Cursor forms of the container brackets: the opening and closing byte
    /// go through the container's own write head, so they cost no buffer
    /// length round trip.
    pub inline fn beginArrayAt(self: *Encoder, c: *Cursor, id: *const anyopaque) EncodeError!void {
        try self.open(id, .array);
        if (c.room() == 0) try c.refill(scalar_room);
        c.p[0] = '[';
        c.p += 1;
    }

    pub inline fn endArrayAt(self: *Encoder, c: *Cursor) EncodeError!void {
        _ = try self.top(.array);
        const depth = self.guard.depth - 1;
        self.guard.pop();
        if (self.opts.indent_2 and self.has_items[depth]) try c.putNewlineIndent(depth * 2);
        if (c.room() == 0) try c.refill(scalar_room);
        c.p[0] = ']';
        c.p += 1;
        c.sync();
    }

    pub inline fn beginObjectAt(self: *Encoder, c: *Cursor, id: *const anyopaque) EncodeError!void {
        try self.open(id, .object);
        if (c.room() == 0) try c.refill(scalar_room);
        c.p[0] = '{';
        c.p += 1;
    }

    pub inline fn endObjectAt(self: *Encoder, c: *Cursor) EncodeError!void {
        _ = try self.top(.object);
        const depth = self.guard.depth - 1;
        self.guard.pop();
        if (self.opts.indent_2 and self.has_items[depth]) try c.putNewlineIndent(depth * 2);
        if (c.room() == 0) try c.refill(scalar_room);
        c.p[0] = '}';
        c.p += 1;
        c.sync();
    }

    pub inline fn nullValue(self: *Encoder) EncodeError!void {
        try self.buf.appendSlice("null");
    }

    pub inline fn boolValue(self: *Encoder, value: bool) EncodeError!void {
        try self.buf.appendSlice(if (value) "true" else "false");
    }

    /// Decimal spelling of an integer whose magnitude is one `u64`, written
    /// straight into the output buffer after one capacity check.
    pub inline fn intMagnitude(self: *Encoder, negative: bool, magnitude: u64) EncodeError!void {
        if (self.opts.strict_integer and magnitude > max_strict_integer) return error.StrictInteger;
        try self.buf.appendInt(negative, magnitude);
    }

    /// `value` is base-10 ASCII, already converted by the interpreter.
    pub fn intDecimal(self: *Encoder, value: []const u8) EncodeError!void {
        if (self.opts.strict_integer and !decimalWithin53(value)) return error.StrictInteger;
        try self.buf.appendSlice(value);
    }

    /// Shortest round-trip scientific form: the token always contains an
    /// exponent, so `loads` returns a `float` for `0e0` and `-0e0` too.
    pub fn floatValue(self: *Encoder, value: f64) EncodeError!void {
        if (!std.math.isFinite(value)) return error.NonFiniteFloat;
        if (try self.buf.appendShortFloat(value)) return;
        var tmp: [64]u8 = undefined;
        const text = std.fmt.float.render(&tmp, value, .{ .mode = .scientific }) catch
            return error.NoMemory;
        try self.buf.appendSlice(text);
    }

    /// String body with the minimal escapes: quote, backslash, the five
    /// short control escapes, and any other byte below 0x20 as `\u00xx`.
    /// Bytes at or above 0x20 are written through, so the caller's valid
    /// UTF-8 stays UTF-8.  Runs without a byte to escape are found in 16-byte
    /// blocks and copied whole.
    pub fn stringValue(self: *Encoder, value: []const u8) EncodeError!void {
        try self.buf.appendByte('"');
        var i: usize = 0;
        var run: usize = 0;
        while (i + 16 <= value.len) {
            const block: @Vector(16, u8) = value[i..][0..16].*;
            var mask = specialMask(block);
            if (mask == 0) {
                i += 16;
                continue;
            }
            const end = i + 16;
            while (mask != 0) {
                const pos = i + @as(usize, @ctz(mask));
                if (pos > run) try self.buf.appendSlice(value[run..pos]);
                try self.escapeByte(value[pos]);
                run = pos + 1;
                mask &= mask - 1;
            }
            i = end;
        }
        while (i + 8 <= value.len) {
            const word: u64 = @bitCast(value[i..][0..8].*);
            if (cleanWord(word)) {
                i += 8;
                continue;
            }
            const end = i + 8;
            try self.scanEscapes(value, &i, end, &run);
        }
        try self.scanEscapes(value, &i, value.len, &run);
        if (run < value.len) try self.buf.appendSlice(value[run..]);
        try self.buf.appendByte('"');
    }

    /// Copy the clean prefix of `value[start..end]`, writing each escape and
    /// leaving `run` at the first byte after the last one written.
    inline fn scanEscapes(
        self: *Encoder,
        value: []const u8,
        start: *usize,
        end: usize,
        run: *usize,
    ) EncodeError!void {
        var i = start.*;
        while (i < end) : (i += 1) {
            const b = value[i];
            if (needsEscape(b)) {
                if (i > run.*) try self.buf.appendSlice(value[run.*..i]);
                try self.escapeByte(b);
                run.* = i + 1;
            }
        }
        start.* = i;
    }

    inline fn escapeByte(self: *Encoder, b: u8) EncodeError!void {
        switch (b) {
            '"' => try self.buf.appendSlice("\\\""),
            '\\' => try self.buf.appendSlice("\\\\"),
            0x08 => try self.buf.appendSlice("\\b"),
            0x0c => try self.buf.appendSlice("\\f"),
            '\n' => try self.buf.appendSlice("\\n"),
            '\r' => try self.buf.appendSlice("\\r"),
            '\t' => try self.buf.appendSlice("\\t"),
            else => {
                const esc = [6]u8{ '\\', 'u', '0', '0', hex[b >> 4], hex[b & 0xf] };
                try self.buf.appendSlice(&esc);
            },
        }
    }
};
