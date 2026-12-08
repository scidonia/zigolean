// tape_fallback.zig -- the general producer `leanllvm_json_tape`, in Zig.
//
// This is `kernel/json/tape_native.c` together with the walk it includes
// (`kernel/json/tape_walk.c`) and the list-driven expander `s2_string_body`
// reaches in `kernel/json/escape.c` (`us_dec_x` and its kernels), transcribed
// at the pinned native revision (Lean-LLVM 89250da).  The staging is
// `tape_native.c`'s call order: the input bound, the byte-order mark, one
// allocation holding the entry stream, the escape list, the decoded-body
// scratch and the padded window, then the block loop (`s1_masks`, the entry
// word, `entry_b8`, the escape list), the gated UTF-8 stage, and the walk.
//
// The sink is this file's writer, the shape `tape_native.c` gives the walk:
// one 64-bit record per token, the separator gaps recovered from the source,
// the source-body noncharacter policy, and the four status classes mapped to
// `tape_outcome` by name.  The walk is `tape_walk.c`'s state machine at
// `TAPE_WALK_DIRECT`, and its two body verdicts are the native walk's: a body
// with an escape-list entry is decoded through the expander below and scanned
// for an encoded surrogate (offset `quote+1+sur`) and a noncharacter (offset
// through `tw_source_offset`), a body without one is its own source span, and
// the token-limit event is counted after the decoded scan and before the
// noncharacter refusal.  Those two orderings are why the general walk is not
// the validate-only validator.
//
// The stages defined outside this unit are called through their C externs and
// never imported, so each symbol has one definition in the archive:
// `leanllvm_json_s1_masks` is `Export/tape_s1.zig`'s (`s1_zig.o`), the entry
// emitter is `Export/tape_entry.zig`'s (`entry_zig.o`), the escape-position
// list is `Export/tape_escape.zig`'s (`escape_zig.o`), the UTF-8 verdict is
// `Export/tape_utf8.zig`'s (`utf8_zig.o`), and `llzig_body_scan` /
// `llzig_gap_recover` are `Export/tape_helpers.zig`'s (`helpers_zig.o`).
// The expander is ported here rather than called, so this object references no
// `leanllvm_json_escape_expand`.
//
// Nothing here is a proof; the differential runner is the evidence.

const std = @import("std");

/// `tape_native.h`'s `tape_outcome`.
const TapeOutcome = extern struct {
    status: u64,
    reason: u64,
    found: u64,
    lit: u64,
    offset: u64,
    count: u64,
};

/// `s1_block.h`'s carry and mask words.
const S1Carry = extern struct {
    esc_open: u64,
    esc_ppar: u64,
    im_carry: u64,
};

const S1Masks = extern struct {
    quote: u64,
    delim: u64,
    in_string: u64,
    ws: u64,
    backslash: u64,
    ctl: u64,
};

/// `tape_sink.h`'s limits and error.
const LoadsLimits = extern struct {
    max_input_bytes: u64,
    max_depth: u64,
    max_tokens: u64,
};

const LoadsError = extern struct {
    result: c_int,
    reason: c_int,
    offset: u64,
};

extern fn leanllvm_json_s1_masks(p: [*]const u8, carry: *S1Carry, out: *S1Masks) void;
extern fn leanllvm_json_escape_list(
    bs: u64,
    ctl: u64,
    im: u64,
    blk0: u64,
    xp: [*]u32,
    xn: *u64,
    carry: [*]u64,
) void;
extern fn leanllvm_json_entry_b8(
    ent: *const u64,
    blk0: u64,
    nblk: u64,
    out: [*]u32,
    k: u64,
) u64;
extern fn leanllvm_json_utf8(b: [*]const u8, n: u64, ungated: c_int) u64;
extern fn llzig_body_scan(p: [*]const u8, n: u64, nc: *u64, sur: *u64) c_uint;
extern fn llzig_gap_recover(
    b: [*]const u8,
    n: u64,
    ix: [*]const u32,
    nix: u64,
    k: u64,
    pos: u64,
    has_err: *c_int,
    err_off: *u64,
) void;
extern fn malloc(size: usize) ?*anyopaque;
extern fn free(ptr: ?*anyopaque) void;

/// `TAPE_INPUT_BOUND`: a record holds 30-bit offsets.
const input_bound: u64 = (1 << 30) - 1;

const status_ok: u64 = 0;
const status_invalid: u64 = 1;
const status_input_too_long: u64 = 2;
const status_depth_exceeded: u64 = 3;
const status_out_of_capacity: u64 = 4;
const status_no_memory: u64 = 5;

/// `tape_native.h`'s `TAPE_REJECT_*`.  `tape_reject_of` maps by name, so the
/// walk's `loads_reason` numbers are spelled separately below.
const reject_none: u64 = 0;
const reject_unexpected_end: u64 = 1;
const reject_unexpected_byte: u64 = 2;
const reject_bad_literal: u64 = 3;
const reject_bad_number: u64 = 4;
const reject_unterminated_string: u64 = 5;
const reject_bad_escape: u64 = 6;
const reject_bad_utf8: u64 = 7;
const reject_unpaired_surrogate: u64 = 8;
const reject_noncharacter: u64 = 9;
const reject_control_character: u64 = 10;
const reject_expected_colon: u64 = 11;
const reject_expected_comma: u64 = 12;
const reject_expected_close_bracket: u64 = 13;
const reject_expected_close_brace: u64 = 14;
const reject_trailing_data: u64 = 15;
const reject_byte_order_mark: u64 = 16;

/// `loads_reason`, `tape_sink.h`.
const reason_none: c_int = 0;
const reason_unexpected_end: c_int = 1;
const reason_unexpected_byte: c_int = 2;
const reason_bad_literal: c_int = 3;
const reason_bad_number: c_int = 4;
const reason_unterminated_string: c_int = 5;
const reason_bad_escape: c_int = 6;
const reason_bad_utf8: c_int = 7;
const reason_unpaired_surrogate: c_int = 8;
const reason_control_character: c_int = 9;
const reason_expected_colon: c_int = 10;
const reason_expected_comma: c_int = 11;
const reason_expected_close_bracket: c_int = 12;
const reason_expected_close_brace: c_int = 13;
const reason_trailing_data: c_int = 14;
const reason_byte_order_mark: c_int = 15;
const reason_noncharacter: c_int = 16;
const reason_depth_exceeded: c_int = 18;
const reason_token_limit: c_int = 19;
const reason_sink_abort: c_int = 20;
const reason_no_memory: c_int = 21;

/// `loads_result`, `tape_sink.h`.
const result_ok: c_int = 0;
const result_invalid: c_int = 1;
const result_limit: c_int = 2;
const result_aborted: c_int = 3;
const result_no_memory: c_int = 4;

/// `loads_sink_status`, `tape_sink.h`.
const sink_ok: c_int = 0;
const sink_abort: c_int = 1;
const sink_no_memory: c_int = 2;

/// `tape_bodyscan.h`'s verdict bits.
const body_noncharacter: c_uint = 1;
const body_surrogate: c_uint = 2;

/// `stage2.c`'s decoder slack: the expander's run copies write at most this
/// far past the decoded extent.
const us_slack: u64 = 64;

const pad_before: u64 = 3;
const pad_after: u64 = 128;

/// `MAXD`, the walk's compiled container capacity.
const maxd: usize = 520;
const maxd64: u64 = 520;

const us_fail: u64 = ~@as(u64, 0);

/// `stage2.c`'s `OdCur`, at the fields `s2_string_body` and `od_gap_recover`
/// read without a stream producer.  `ix`/`nix` are the entry stream and its
/// count, `k` the next index; `b`/`n` are the document.
const Cur = struct {
    b: [*]const u8,
    n: u64,
    ix: [*]const u32,
    nix: u64,
    k: u64,
};

// ---------------------------------------------------------------- the sink --

/// `tape_native.c`'s `TapeWriter`.
const TapeWriter = struct {
    rec: [*]u64,
    cap: u64,
    count: u64,
    doc: [*]const u8,
    n: u64,
    prev_stop: u64,
    refuse_reason: u64,
    refuse_offset: u64,
    any_hi: bool,
};

/// `TW_REC(tag, start, stop)`: the three disjoint fields packed into one word.
inline fn twRecWord(tag: u64, start: u64, stop: u64) u64 {
    return tag | (start << 4) | (stop << 34);
}

fn twPush(t: *TapeWriter, w: u64) c_int {
    if (t.count >= t.cap) return sink_abort;
    t.rec[@intCast(t.count)] = w;
    t.count += 1;
    return sink_ok;
}

/// Skip whitespace from the last record's end and recover the separator token
/// (`tw_gap`): `,` is tag 4 and `:` tag 5.
fn twGap(t: *TapeWriter, start: u64) c_int {
    var q = t.prev_stop;
    while (q < start) {
        const c = t.doc[@intCast(q)];
        if (c == ' ' or c == '\t' or c == '\n' or c == '\r') {
            q += 1;
            continue;
        }
        if (c == ',') {
            if (twPush(t, twRecWord(4, q, q + 1)) != sink_ok) return sink_abort;
        } else if (c == ':') {
            if (twPush(t, twRecWord(5, q, q + 1)) != sink_ok) return sink_abort;
        } else {
            break;
        }
        q += 1;
    }
    return sink_ok;
}

fn twRec(t: *TapeWriter, tag: u64, start: u64, stop: u64) c_int {
    var s = twGap(t, start);
    if (s != sink_ok) return s;
    s = twPush(t, twRecWord(tag, start, stop));
    if (s != sink_ok) return s;
    t.prev_stop = stop;
    return sink_ok;
}

fn twOpenObject(t: *TapeWriter, o: u64) c_int {
    return twRec(t, 2, o, o + 1);
}
fn twCloseObject(t: *TapeWriter, o: u64) c_int {
    return twRec(t, 3, o, o + 1);
}
fn twOpenArray(t: *TapeWriter, o: u64) c_int {
    return twRec(t, 0, o, o + 1);
}
fn twCloseArray(t: *TapeWriter, o: u64) c_int {
    return twRec(t, 1, o, o + 1);
}

/// `tw_policy`: the source-body half of the noncharacter policy.  A document
/// without a byte 0xB7 or 0xBF cannot hold a noncharacter, and `any_hi` says
/// the whole document lacks one.
fn twPolicy(t: *TapeWriter, o: u64, p: [*]const u8, n: u64) c_int {
    if (!t.any_hi) return sink_ok;
    var at: u64 = 0;
    var sur: u64 = 0;
    if ((llzig_body_scan(p, n, &at, &sur) & body_noncharacter) != 0) {
        t.refuse_reason = reject_noncharacter;
        t.refuse_offset = o + at;
        return sink_abort;
    }
    return sink_ok;
}

/// `tw_body`: a key and a string are both tag 10, with the span carrying the
/// quotes (`start = o - 1`, `stop = close + 1`).  A source span is checked by
/// the sink's own policy; a decoded span has already been scanned by the walk.
fn twBody(
    t: *TapeWriter,
    o: u64,
    close: u64,
    p: [*]const u8,
    n: u64,
    span_input: bool,
) c_int {
    if (span_input) {
        const s = twPolicy(t, o, p, n);
        if (s != sink_ok) return s;
    }
    return twRec(t, 10, o - 1, close + 1);
}

fn twKey(
    t: *TapeWriter,
    o: u64,
    close: u64,
    p: [*]const u8,
    n: u64,
    span_input: bool,
) c_int {
    return twBody(t, o, close, p, n, span_input);
}

fn twString(
    t: *TapeWriter,
    o: u64,
    close: u64,
    p: [*]const u8,
    n: u64,
    span_input: bool,
) c_int {
    return twBody(t, o, close, p, n, span_input);
}

fn twNumber(t: *TapeWriter, o: u64, n: u64) c_int {
    return twRec(t, 9, o, o + n);
}

fn twBoolean(t: *TapeWriter, o: u64, value: bool) c_int {
    return twRec(t, if (value) 7 else 8, o, if (value) o + 4 else o + 5);
}

fn twNull(t: *TapeWriter, o: u64) c_int {
    return twRec(t, 6, o, o + 4);
}

// ------------------------------------------------------------- the expander --
// `escape.c`'s list-driven decoder at `US_XP_DIAG=0` and `US_EMIT4=1`.  The
// run copies are exact-length copies of the pinned vector stores: the stores
// over-write up to 31 bytes past the run, which no consumer reads (the decoded
// span is `outn`), so the bytes inside the run are the same either way.

/// `UJ_UNESC`: the eight one-character escapes, -1 for everything else.
const uj_unesc: [256]i8 = blk: {
    var t: [256]i8 = @splat(-1);
    t['"'] = '"';
    t['\\'] = '\\';
    t['/'] = '/';
    t['b'] = 8;
    t['f'] = 12;
    t['n'] = 10;
    t['r'] = 13;
    t['t'] = 9;
    break :blk t;
};

/// `uj_enc_word`: encode any code point, including a lone surrogate, into a
/// four-byte word and set its length.
fn ujEncWord(cp: u32, lenp: *i32) u32 {
    const v2: u32 = (0xC0 | (cp >> 6)) | ((0x80 | (cp & 0x3F)) << 8);
    const v3: u32 = (0xE0 | (cp >> 12)) |
        ((0x80 | ((cp >> 6) & 0x3F)) << 8) |
        ((0x80 | (cp & 0x3F)) << 16);
    const v4: u32 = (0xF0 | (cp >> 18)) |
        ((0x80 | ((cp >> 12) & 0x3F)) << 8) |
        ((0x80 | ((cp >> 6) & 0x3F)) << 16) |
        ((0x80 | (cp & 0x3F)) << 24);
    const g2 = cp >= 0x80;
    const g3 = cp >= 0x800;
    const g4 = cp >= 0x10000;
    var v = cp;
    if (g2) v = v2;
    if (g3) v = v3;
    if (g4) v = v4;
    lenp.* = 1 + @as(i32, @intFromBool(g2)) + @as(i32, @intFromBool(g3)) +
        @as(i32, @intFromBool(g4));
    return v;
}

/// `us_hex4_pshufb`: four hex digits validated and combined.  The vector arm
/// reads a sixteenth-byte window and only the first four lanes decide; this
/// reads exactly the four digits, with the same validity test and value.
fn usHex4(q: [*]const u8, out: *u32) bool {
    var v: u32 = 0;
    var i: usize = 0;
    while (i < 4) : (i += 1) {
        const c = q[i];
        var d: u32 = undefined;
        if (c >= '0' and c <= '9') {
            d = c - '0';
        } else {
            const l = c | 0x20;
            if (l < 'a' or l > 'f') return false;
            d = l - 'a' + 10;
        }
        v = (v << 4) | d;
    }
    out.* = v;
    return true;
}

/// `us_emit`: write the encoded word and advance the decoded cursor.  The
/// pinned store is four bytes; the length decides the advance.
fn usEmit(cp: u32, dst: [*]u8, jp: *u64) void {
    var len: i32 = 0;
    const w = ujEncWord(cp, &len);
    const p: *align(1) u32 = @ptrCast(dst + @as(usize, @intCast(jp.*)));
    p.* = w;
    jp.* += @intCast(len);
}

/// `us_esc_u`: a `\uXXXX` escape, joining a surrogate pair when the next
/// escape is its low half.
fn usEscU(
    p: [*]const u8,
    n: u64,
    i: u64,
    dst: [*]u8,
    jp: *u64,
    advp: *u64,
    err: *u64,
) bool {
    if (i + 6 > n) {
        err.* = i;
        return false;
    }
    var cp: u32 = undefined;
    if (!usHex4(p + @as(usize, @intCast(i + 2)), &cp)) {
        err.* = i;
        return false;
    }
    var adv: u64 = 6;
    if ((cp -% 0xD800) < 0x400 and i + 12 <= n and
        p[@intCast(i + 6)] == '\\' and p[@intCast(i + 7)] == 'u')
    {
        var lo: u32 = undefined;
        if (usHex4(p + @as(usize, @intCast(i + 8)), &lo) and
            (lo -% 0xDC00) < 0x400)
        {
            cp = 0x10000 + ((cp - 0xD800) << 10) + (lo - 0xDC00);
            adv = 12;
        }
    }
    usEmit(cp, dst, jp);
    advp.* = adv;
    return true;
}

/// `us_esc`: a simple escape or a `\u` escape starting at `p[i]`.
fn usEsc(
    p: [*]const u8,
    n: u64,
    i: u64,
    dst: [*]u8,
    jp: *u64,
    advp: *u64,
    err: *u64,
) bool {
    if (i + 1 >= n) {
        err.* = i;
        return false;
    }
    const c1 = p[@intCast(i + 1)];
    const sv = uj_unesc[c1];
    if (sv >= 0) {
        dst[@intCast(jp.*)] = @intCast(sv);
        jp.* += 1;
        advp.* = 2;
        return true;
    }
    if (c1 != 'u') {
        err.* = i;
        return false;
    }
    return usEscU(p, n, i, dst, jp, advp, err);
}

/// `us_run_long`: a run of any length, in 64-byte chunks then a tail.
fn usRunLong(p: [*]const u8, dst: [*]u8, len: u64) void {
    var k: u64 = 0;
    while (len - k > 64) {
        @memcpy(
            dst[@intCast(k)..@intCast(k + 64)],
            p[@intCast(k)..@intCast(k + 64)],
        );
        k += 64;
    }
    const rest = len - k;
    @memcpy(
        dst[@intCast(k)..@intCast(k + rest)],
        p[@intCast(k)..@intCast(k + rest)],
    );
}

/// `us_dec_x`: decode the body `p[0..n)`, whose escape positions are
/// `xp[*xj..nxp)` at document base `pos0`.  Returns the decoded length, or
/// `us_fail` with `*err` the body-relative offending byte and `*xj` advanced.
fn usDecX(
    p: [*]const u8,
    n: u64,
    dst: [*]u8,
    err: *u64,
    xp: [*]const u32,
    xj: *u64,
    nxp: u64,
    pos0: u64,
) u64 {
    var k = xj.*;
    var i: u64 = 0;
    var j: u64 = 0;
    const endp = pos0 + n;
    while (k < nxp and @as(u64, xp[@intCast(k)]) < pos0) k += 1;
    while (k < nxp) {
        const q: u64 = xp[@intCast(k)];
        if (q >= endp) break;
        k += 1;
        const b = q - pos0;
        usRunLong(p + @as(usize, @intCast(i)), dst + @as(usize, @intCast(j)), b - i);
        j += b - i;
        if (p[@intCast(b)] < 0x20) {
            err.* = b;
            xj.* = k;
            return us_fail;
        }
        var adv: u64 = undefined;
        if (!usEsc(p, n, b, dst, &j, &adv, err)) {
            xj.* = k;
            return us_fail;
        }
        i = b + adv;
        // A decoded escape consumes at most one further position: the second
        // `\u` of a surrogate pair, which is exactly the `adv == 12` case.
        k += @intFromBool(adv == 12);
    }
    usRunLong(p + @as(usize, @intCast(i)), dst + @as(usize, @intCast(j)), n - i);
    xj.* = k;
    return j + (n - i);
}

/// `stage2.c`'s `s2_string_body`: the list classifies the body, and only a
/// body with an entry in `[pos0, pos0+len)` is decoded.  Returns the form (1
/// source, 2 decoded) and sets `*outn`; on failure sets `*fail_off` to the
/// document offset of the offending byte and returns 0.
fn s2StringBody(
    body: [*]const u8,
    len: u64,
    dst: [*]u8,
    outn: *u64,
    xp: [*]const u32,
    xj: *u64,
    nxp: u64,
    pos0: u64,
    fail_off: *u64,
) u8 {
    while (xj.* < nxp and @as(u64, xp[@intCast(xj.*)]) < pos0) xj.* += 1;
    if (!(xj.* < nxp and @as(u64, xp[@intCast(xj.*)]) < pos0 + len)) {
        outn.* = len; // form (a)
        return 1;
    }
    var ei: u64 = 0;
    const on = usDecX(body, len, dst, &ei, xp, xj, nxp, pos0);
    if (on == us_fail) {
        fail_off.* = pos0 + ei;
        return 0;
    }
    outn.* = on; // form (b)
    return 2;
}

// ---------------------------------------------------------------- the walk --

/// `tw_has_nonchar_byte`: every noncharacter's UTF-8 encoding holds 0xB7 or
/// 0xBF, so a document without either byte needs no per-body policy scan.
fn hasNoncharByte(p: [*]const u8, n: u64) bool {
    var i: u64 = 0;
    while (i + 32 <= n) : (i += 32) {
        const v = @as(
            *align(1) const @Vector(32, u8),
            @ptrCast(p + @as(usize, @intCast(i))),
        ).*;
        const eq = (v == @as(@Vector(32, u8), @splat(0xB7))) |
            (v == @as(@Vector(32, u8), @splat(0xBF)));
        const bits: u32 = @bitCast(eq);
        if (bits != 0) return true;
    }
    while (i < n) : (i += 1) {
        if (p[@intCast(i)] == 0xB7 or p[@intCast(i)] == 0xBF) return true;
    }
    return false;
}

/// `tape_utf8_tail_complete`: the document's final character is complete.
fn utf8TailComplete(b: [*]const u8, n: u64) bool {
    if (n == 0) return true;
    var i = n - 1;
    var cont: u64 = 0;
    while (i > 0 and (b[@intCast(i)] & 0xC0) == 0x80 and cont < 3) {
        i -= 1;
        cont += 1;
    }
    const c = b[@intCast(i)];
    const need: u64 = if (c < 0x80)
        1
    else if (c >= 0xC2 and c <= 0xDF)
        2
    else if (c >= 0xE0 and c <= 0xEF)
        3
    else if (c >= 0xF0 and c <= 0xF4)
        4
    else
        return false;
    return (n - i) == need;
}

/// `tape_reject_of`: the walk's reason as `Reject`'s constructor number.
fn rejectOf(r: c_int) u64 {
    return switch (r) {
        reason_unexpected_end => reject_unexpected_end,
        reason_unexpected_byte => reject_unexpected_byte,
        reason_bad_literal => reject_bad_literal,
        reason_bad_number => reject_bad_number,
        reason_unterminated_string => reject_unterminated_string,
        reason_bad_escape => reject_bad_escape,
        reason_bad_utf8 => reject_bad_utf8,
        reason_unpaired_surrogate => reject_unpaired_surrogate,
        reason_control_character => reject_control_character,
        reason_expected_colon => reject_expected_colon,
        reason_expected_comma => reject_expected_comma,
        reason_expected_close_bracket => reject_expected_close_bracket,
        reason_expected_close_brace => reject_expected_close_brace,
        reason_trailing_data => reject_trailing_data,
        reason_byte_order_mark => reject_byte_order_mark,
        reason_noncharacter => reject_noncharacter,
        else => reject_none,
    };
}

/// `tape_literal_of`: the keyword a `badLiteral` refusal was checking.
fn literalOf(b: [*]const u8, n: u64, off: u64) u64 {
    var i = off;
    if (n == 0) return 0;
    if (i >= n) i = n - 1;
    while (i > 0) {
        const c = b[@intCast(i - 1)];
        if ((c >= 'a' and c <= 'z') or (c >= 'A' and c <= 'Z'))
            i -= 1
        else
            break;
    }
    if (b[@intCast(i)] == 'n') return 0;
    if (b[@intCast(i)] == 't') return 1;
    if (b[@intCast(i)] == 'f') return 2;
    return 0;
}

/// `tape_bodyscan.h`'s `tw_hex4`: the four digits of an already-validated
/// `\uXXXX` escape.
fn twHex4(q: [*]const u8) u32 {
    var v: u32 = 0;
    var i: usize = 0;
    while (i < 4) : (i += 1) {
        const c = q[i];
        v <<= 4;
        if (c >= '0' and c <= '9')
            v |= @as(u32, c - '0')
        else if (c >= 'a' and c <= 'f')
            v |= @as(u32, c - 'a') + 10
        else
            v |= @as(u32, c - 'A') + 10;
    }
    return v;
}

/// `tape_bodyscan.h`'s `tw_source_offset`: the source byte that produced the
/// decoded byte `d` of the body `b[quote+1, close)`.
fn sourceOffset(b: [*]const u8, quote: u64, close: u64, d: u64) u64 {
    var s = quote + 1;
    var dec: u64 = 0;
    while (s < close) {
        if (b[@intCast(s)] != '\\') {
            if (dec == d) return s;
            dec += 1;
            s += 1;
            continue;
        }
        if (s + 5 < close and b[@intCast(s + 1)] == 'u') {
            const cp = twHex4(b + @as(usize, @intCast(s + 2)));
            var width: u64 = undefined;
            if (cp >= 0xD800 and cp <= 0xDBFF and s + 11 < close and
                b[@intCast(s + 6)] == '\\' and b[@intCast(s + 7)] == 'u')
                width = 4
            else if (cp < 0x80)
                width = 1
            else if (cp < 0x800)
                width = 2
            else
                width = 3;
            if (dec <= d and d < dec + width) return s;
            dec += width;
            s += if (width == 4) 12 else 6;
            continue;
        }
        if (dec == d) return s;
        dec += 1;
        s += 2;
    }
    return quote + 1;
}

/// The walk's failure channel and its one counter.  `tokens` counts callbacks
/// attempted, which is the no-event walk's own count.
const Walk = struct {
    err: *LoadsError,
    tw: *TapeWriter,
    tokens: u64,
    max_tokens: u64,
};

fn walkInvalid(w: *Walk, reason: c_int, offset: u64) c_int {
    w.err.result = result_invalid;
    w.err.reason = reason;
    w.err.offset = offset;
    return result_invalid;
}

fn walkLimit(w: *Walk, reason: c_int, offset: u64) c_int {
    w.err.result = result_limit;
    w.err.reason = reason;
    w.err.offset = offset;
    return result_limit;
}

/// The sink's own failure: the walk stops and reports the transport result.
fn walkSink(w: *Walk, st: c_int, offset: u64) c_int {
    if (st == sink_ok) return result_ok;
    w.err.result = if (st == sink_no_memory) result_no_memory else result_aborted;
    w.err.reason = if (st == sink_no_memory) reason_no_memory else reason_sink_abort;
    w.err.offset = offset;
    return w.err.result;
}

/// Count one event against `max_tokens` before it is delivered.
inline fn ev(w: *Walk, off: u64) ?c_int {
    if (w.tokens >= w.max_tokens) return walkLimit(w, reason_token_limit, off);
    w.tokens += 1;
    return null;
}

/// `stage2.c`'s `num_scan`, with the final conversion removed: the certified
/// walk's number rule is grammatical, and the value is never read.
fn numGrammar(p: [*]const u8, n: u64, err: *u64) bool {
    var i: u64 = 0;
    if (i < n and p[@intCast(i)] == '-') i += 1;
    if (i >= n) {
        err.* = i;
        return false;
    }
    if (p[@intCast(i)] == '0') {
        i += 1;
    } else if (p[@intCast(i)] >= '1' and p[@intCast(i)] <= '9') {
        while (i < n and p[@intCast(i)] >= '0' and p[@intCast(i)] <= '9') i += 1;
    } else {
        err.* = i;
        return false;
    }
    if (i < n and p[@intCast(i)] == '.') {
        i += 1;
        if (i >= n or p[@intCast(i)] < '0' or p[@intCast(i)] > '9') {
            err.* = i;
            return false;
        }
        while (i < n and p[@intCast(i)] >= '0' and p[@intCast(i)] <= '9') i += 1;
    }
    if (i < n and (p[@intCast(i)] == 'e' or p[@intCast(i)] == 'E')) {
        i += 1;
        if (i < n and (p[@intCast(i)] == '+' or p[@intCast(i)] == '-')) i += 1;
        if (i >= n or p[@intCast(i)] < '0' or p[@intCast(i)] > '9') {
            err.* = i;
            return false;
        }
        while (i < n and p[@intCast(i)] >= '0' and p[@intCast(i)] <= '9') i += 1;
    }
    if (i != n) {
        err.* = i;
        return false;
    }
    return true;
}

/// `tape_walk.c`'s `ne_lit`: the literal check with the first differing index.
fn neLit(q: [*]const u8, n: u64, lit: []const u8, ei: *u64) bool {
    const ln: u64 = lit.len;
    var i: u64 = 0;
    while (i < ln) : (i += 1) {
        if (i >= n) {
            ei.* = i;
            return false;
        }
        if (q[@intCast(i)] != lit[@intCast(i)]) {
            ei.* = i;
            return false;
        }
    }
    if (n != ln) {
        ei.* = ln;
        return false;
    }
    return true;
}

/// `walk_body`: deliver one key or string body and return the walk's status.
fn walkBody(
    w: *Walk,
    c: *Cur,
    win: [*]const u8,
    scratch: [*]u8,
    scratchcap: u64,
    xp: [*]const u32,
    xj: *u64,
    nxp: u64,
    quote: u64,
    close: u64,
    is_key: bool,
) c_int {
    const pos0 = quote + 1;
    const body = win + @as(usize, @intCast(pos0));
    const len = close - quote - 1;
    // The caller stages `n + US_SLACK`; a violation is a staging bug, and the
    // sink's MemoryError channel is the truthful refusal for it.
    if (len + us_slack > scratchcap) {
        w.err.result = result_no_memory;
        w.err.reason = reason_no_memory;
        w.err.offset = pos0;
        return result_no_memory;
    }
    var outn: u64 = 0;
    var fail_off: u64 = 0;
    const form = s2StringBody(body, len, scratch, &outn, xp, xj, nxp, pos0, &fail_off);
    if (form == 0) {
        // The expander refuses a control byte at that byte itself, a malformed
        // escape at its backslash; the reason is the source byte's class.
        const off = fail_off;
        const reason: c_int = if (off < c.n and c.b[@intCast(off)] < 0x20)
            reason_control_character
        else
            reason_bad_escape;
        return walkInvalid(w, reason, off);
    }
    var p: [*]const u8 = undefined;
    var pn: u64 = 0;
    var span_input = false;
    var nonchar = false;
    var nonchar_at: u64 = 0;
    if (form == 1) {
        p = body;
        pn = len;
        span_input = true;
    } else {
        // The decoded body is the only place an escaped code point exists; a
        // lone surrogate is encoded as ED A0..BF, and the same pass applies the
        // noncharacter policy.
        var nc: u64 = 0;
        var sur: u64 = 0;
        const pol = llzig_body_scan(scratch, outn, &nc, &sur);
        if ((pol & body_surrogate) != 0)
            return walkInvalid(w, reason_unpaired_surrogate, pos0 + sur);
        p = scratch;
        pn = outn;
        nonchar = (pol & body_noncharacter) != 0;
        nonchar_at = nc;
    }
    if (ev(w, pos0)) |r| return r;
    // After the token the walk would have counted: the reported position is
    // the source byte the expander read for the decoded one.
    if (nonchar)
        return walkInvalid(w, reason_noncharacter, sourceOffset(win, quote, close, nonchar_at));
    const st = if (is_key)
        twKey(w.tw, pos0, close, p, pn, span_input)
    else
        twString(w.tw, pos0, close, p, pn, span_input);
    return walkSink(w, st, pos0);
}

/// The walk's states: `tape_walk.c`'s labels.
const State = enum {
    value,
    obj_first,
    obj_key,
    key_body,
    string_value,
    expect_colon,
    arr_first,
    close_obj,
    close_arr,
    after_value,
    scalar,
    accept,
};

/// `TAPE_WALK_DIRECT`'s `leanllvm_json_walk`.
fn walk(
    doc: [*]const u8,
    win: [*]const u8,
    n: u64,
    ep: [*]const u32,
    nep: u64,
    xp: [*]const u32,
    nxp: u64,
    scratch: [*]u8,
    scratchcap: u64,
    lim: *const LoadsLimits,
    tw: *TapeWriter,
    err: *LoadsError,
) c_int {
    var k: u64 = 0;
    var xj: u64 = 0;
    var stk: [maxd]u8 = undefined;
    var sp: u32 = 0;
    var frame: u8 = 0;
    var p: u64 = 0;
    var c = Cur{ .b = doc, .n = n, .ix = ep, .nix = nep, .k = 0 };
    var w = Walk{
        .err = err,
        .tw = tw,
        .tokens = 0,
        .max_tokens = lim.max_tokens,
    };

    err.result = result_ok;
    err.reason = reason_none;
    err.offset = 0;

    const depth_lim: u64 = if (lim.max_depth < maxd64) lim.max_depth else maxd64;

    var state: State = .value;
    while (true) {
        switch (state) {
            .value => {
                if (k >= nep) return walkInvalid(&w, reason_unexpected_end, n);
                p = ep[@intCast(k)];
                k += 1;
                if (doc[@intCast(p)] == '{') {
                    if (@as(u64, sp) >= depth_lim)
                        return walkLimit(&w, reason_depth_exceeded, p);
                    if (sp != 0) stk[@intCast(sp - 1)] = frame;
                    frame = 0;
                    sp += 1;
                    if (ev(&w, p)) |r| return r;
                    const r = walkSink(&w, twOpenObject(tw, p), p);
                    if (r != result_ok) return r;
                    state = .obj_first;
                } else if (doc[@intCast(p)] == '[') {
                    if (@as(u64, sp) >= depth_lim)
                        return walkLimit(&w, reason_depth_exceeded, p);
                    if (sp != 0) stk[@intCast(sp - 1)] = frame;
                    frame = 1;
                    sp += 1;
                    if (ev(&w, p)) |r| return r;
                    const r = walkSink(&w, twOpenArray(tw, p), p);
                    if (r != result_ok) return r;
                    state = .arr_first;
                } else if (doc[@intCast(p)] == '"') {
                    state = .string_value;
                } else {
                    state = .scalar;
                }
            },

            .obj_first => {
                if (k >= nep) return walkInvalid(&w, reason_unexpected_end, n);
                p = ep[@intCast(k)];
                if (doc[@intCast(p)] == '}') {
                    k += 1;
                    if (ev(&w, p)) |r| return r;
                    const r = walkSink(&w, twCloseObject(tw, p), p);
                    if (r != result_ok) return r;
                    state = .close_obj;
                } else {
                    if (doc[@intCast(p)] != '"')
                        return walkInvalid(&w, reason_unexpected_byte, p);
                    k += 1;
                    state = .key_body;
                }
            },

            .obj_key => {
                if (k >= nep) return walkInvalid(&w, reason_unexpected_end, n);
                p = ep[@intCast(k)];
                if (doc[@intCast(p)] != '"')
                    return walkInvalid(&w, reason_unexpected_byte, p);
                k += 1;
                state = .key_body;
            },

            .key_body => {
                if (k >= nep) return walkInvalid(&w, reason_unterminated_string, p);
                const close: u64 = ep[@intCast(k)];
                k += 1;
                c.k = k;
                if (close >= n) return walkInvalid(&w, reason_unexpected_end, p);
                const r = walkBody(
                    &w, &c, win, scratch, scratchcap, xp, &xj, nxp,
                    p, close, true,
                );
                if (r != result_ok) return r;
                state = .expect_colon;
            },

            .string_value => {
                if (k >= nep) return walkInvalid(&w, reason_unterminated_string, p);
                const close: u64 = ep[@intCast(k)];
                k += 1;
                c.k = k;
                if (close >= n) return walkInvalid(&w, reason_unexpected_end, p);
                const r = walkBody(
                    &w, &c, win, scratch, scratchcap, xp, &xj, nxp,
                    p, close, false,
                );
                if (r != result_ok) return r;
                state = .after_value;
            },

            .expect_colon => {
                if (k >= nep) return walkInvalid(&w, reason_expected_colon, n);
                p = ep[@intCast(k)];
                k += 1;
                if (doc[@intCast(p)] != ':')
                    return walkInvalid(&w, reason_expected_colon, p);
                state = .value;
            },

            .arr_first => {
                if (k >= nep) return walkInvalid(&w, reason_unexpected_end, n);
                p = ep[@intCast(k)];
                if (doc[@intCast(p)] == ']') {
                    k += 1;
                    if (ev(&w, p)) |r| return r;
                    const r = walkSink(&w, twCloseArray(tw, p), p);
                    if (r != result_ok) return r;
                    state = .close_arr;
                } else {
                    state = .value;
                }
            },

            .close_obj => {
                sp -= 1;
                if (sp != 0) frame = stk[@intCast(sp - 1)];
                state = .after_value;
            },

            .close_arr => {
                sp -= 1;
                if (sp != 0) frame = stk[@intCast(sp - 1)];
                state = .after_value;
            },

            .after_value => {
                if (sp == 0) {
                    // The root value is complete: any further entry is a
                    // refusal at that entry's position; an exhausted stream
                    // accepts.
                    if (k < nep) return walkInvalid(&w, reason_trailing_data, ep[@intCast(k)]);
                    state = .accept;
                } else if (k >= nep) {
                    return walkInvalid(
                        &w,
                        if (frame != 0) reason_expected_close_bracket else reason_expected_close_brace,
                        n,
                    );
                } else {
                    p = ep[@intCast(k)];
                    k += 1;
                    if (frame == 0) {
                        if (doc[@intCast(p)] == '}') {
                            if (ev(&w, p)) |r| return r;
                            const r = walkSink(&w, twCloseObject(tw, p), p);
                            if (r != result_ok) return r;
                            state = .close_obj;
                        } else {
                            if (doc[@intCast(p)] != ',')
                                return walkInvalid(&w, reason_expected_comma, p);
                            state = .obj_key;
                        }
                    } else {
                        if (doc[@intCast(p)] == ']') {
                            if (ev(&w, p)) |r| return r;
                            const r = walkSink(&w, twCloseArray(tw, p), p);
                            if (r != result_ok) return r;
                            state = .close_arr;
                        } else {
                            if (doc[@intCast(p)] != ',')
                                return walkInvalid(&w, reason_expected_comma, p);
                            state = .value;
                        }
                    }
                }
            },

            .scalar => {
                const ip: u64 = if (k >= nep) n else ep[@intCast(k)];
                var ee = p;
                if (ip > p and !isWs(doc[@intCast(ip - 1)])) {
                    ee = ip;
                } else {
                    while (ee < ip and !isWs(doc[@intCast(ee)])) ee += 1;
                }
                c.k = k;
                const c0 = doc[@intCast(p)];
                if (c0 == '-' or (c0 >= '0' and c0 <= '9')) {
                    var ei: u64 = 0;
                    if (!numGrammar(doc + @as(usize, @intCast(p)), ee - p, &ei)) {
                        var off = p + ei;
                        var has_err: c_int = 0;
                        var gap_off: u64 = 0;
                        llzig_gap_recover(c.b, c.n, c.ix, c.nix, c.k, p, &has_err, &gap_off);
                        if (has_err != 0) off = gap_off;
                        return walkInvalid(&w, reason_bad_number, off);
                    }
                    if (ev(&w, p)) |r| return r;
                    const r = walkSink(&w, twNumber(tw, p, ee - p), p);
                    if (r != result_ok) return r;
                } else {
                    var lit: []const u8 = undefined;
                    var is_bool = false;
                    var val = false;
                    if (c0 == 't') {
                        lit = "true";
                        is_bool = true;
                        val = true;
                    } else if (c0 == 'f') {
                        lit = "false";
                        is_bool = true;
                        val = false;
                    } else if (c0 == 'n') {
                        lit = "null";
                        is_bool = false;
                    } else {
                        var off = p;
                        var has_err: c_int = 0;
                        var gap_off: u64 = 0;
                        llzig_gap_recover(c.b, c.n, c.ix, c.nix, c.k, p, &has_err, &gap_off);
                        if (has_err != 0) off = gap_off;
                        return walkInvalid(&w, reason_unexpected_byte, off);
                    }
                    var ei: u64 = 0;
                    if (!neLit(doc + @as(usize, @intCast(p)), ee - p, lit, &ei)) {
                        var off = p + ei;
                        var has_err: c_int = 0;
                        var gap_off: u64 = 0;
                        llzig_gap_recover(c.b, c.n, c.ix, c.nix, c.k, p, &has_err, &gap_off);
                        if (has_err != 0) off = gap_off;
                        return walkInvalid(&w, reason_bad_literal, off);
                    }
                    if (ev(&w, p)) |r| return r;
                    const r = if (is_bool)
                        walkSink(&w, twBoolean(tw, p, val), p)
                    else
                        walkSink(&w, twNull(tw, p), p);
                    if (r != result_ok) return r;
                }
                // Anything between the scalar's first-whitespace end and the
                // next entry is a second token in the same gap.
                if (ee < ip) {
                    var q = ee;
                    while (q < ip and isWs(doc[@intCast(q)])) q += 1;
                    if (q < ip) return walkInvalid(&w, reason_unexpected_byte, q);
                }
                state = .after_value;
            },

            .accept => {
                err.result = result_ok;
                err.reason = reason_none;
                err.offset = 0;
                return result_ok;
            },
        }
    }
}

/// `stage2.c`'s `is_ws`.
inline fn isWs(c: u8) bool {
    return c == ' ' or c == '\n' or c == '\r' or c == '\t';
}

// ------------------------------------------------------------- the entry ----

fn tape(
    data: [*]const u8,
    n: u64,
    max_input: u64,
    max_depth: u64,
    max_tokens: u64,
    rec: [*]u64,
    cap: u64,
    out: *TapeOutcome,
) callconv(.c) u64 {
    out.status = status_ok;
    out.reason = reject_none;
    out.found = 0;
    out.lit = 0;
    out.offset = 0;
    out.count = 0;

    // The input length, then the byte-order mark.
    if (n > max_input or n > input_bound) {
        out.status = status_input_too_long;
        out.offset = n;
        return out.status;
    }
    if (n >= 3 and data[0] == 0xEF and data[1] == 0xBB and data[2] == 0xBF) {
        out.status = status_invalid;
        out.reason = reject_byte_order_mark;
        return out.status;
    }

    // Stage-1 capacities: the entry emitter writes up to seven slots past its
    // counted stream in the last block, and the escape list requires
    // `*xn + 64 + 8` writable entries at every block.
    const nblk = (n + 63) >> 6;
    const ep_words = nblk * 64 + 8;
    const xp_words = nblk * 64 + 72;
    const scratch_bytes = n + us_slack;
    const window_bytes = pad_before + n + pad_after;
    const bytes = (ep_words + xp_words) * 4 + scratch_bytes + window_bytes + 32;
    if (bytes > @as(u64, std.math.maxInt(usize))) {
        out.status = status_no_memory;
        return out.status;
    }

    const raw = malloc(@intCast(bytes)) orelse {
        out.status = status_no_memory;
        return out.status;
    };
    const mem: [*]u8 = @ptrCast(raw);

    // One allocation, sixteen-byte-aligned regions: `ep`, `xp`, `scratch`,
    // `window`.
    var at: usize = (@intFromPtr(mem) + 15) & ~@as(usize, 15);
    const ep: [*]u32 = @ptrFromInt(at);
    at += @intCast(ep_words * 4);
    at = (at + 15) & ~@as(usize, 15);
    const xp: [*]u32 = @ptrFromInt(at);
    at += @intCast(xp_words * 4);
    const scratch: [*]u8 = @ptrFromInt(at);
    at += @intCast(scratch_bytes);
    const window: [*]u8 = @ptrFromInt(at);
    const win: [*]const u8 = window + pad_before;

    // The padded window: zero before and after, the document unchanged in the
    // middle.  Only the padding is zeroed; the document is the copy.
    @memset(window[0..pad_before], 0);
    @memset(window[@intCast(pad_before + n)..@intCast(pad_before + n + pad_after)], 0);
    @memcpy(window[@intCast(pad_before)..@intCast(pad_before + n)], data[0..@intCast(n)]);

    var sc = S1Carry{ .esc_open = 0, .esc_ppar = 0, .im_carry = 0 };
    var prev_s: u64 = 0;
    var xcarry = [2]u64{ 0, 0 };
    var nxp: u64 = 0;
    var nquote: u64 = 0;
    var k: u64 = 0;

    var i: u64 = 0;
    while (i < nblk) : (i += 1) {
        const p = win + @as(usize, @intCast(i << 6));
        var m: S1Masks = undefined;
        leanllvm_json_s1_masks(p, &sc, &m);
        nquote |= m.quote;
        const s = ~(m.quote | m.delim | m.in_string | m.ws);
        var ent = m.quote | (m.delim & ~m.in_string);
        ent |= s & ~((s << 1) | prev_s);
        prev_s = s >> 63;
        const lim64 = n - (i << 6);
        if (lim64 < 64) ent &= (@as(u64, 1) << @intCast(lim64)) - 1;
        k = leanllvm_json_entry_b8(&ent, i, 1, ep, k);
        leanllvm_json_escape_list(m.backslash, m.ctl, m.in_string, i, xp, &nxp, &xcarry);
    }

    if (leanllvm_json_utf8(win, n, 0) != 0 or !utf8TailComplete(win, n)) {
        free(raw);
        out.status = status_invalid;
        out.reason = reject_bad_utf8;
        out.offset = n;
        return out.status;
    }

    const lim = LoadsLimits{
        .max_input_bytes = max_input,
        .max_depth = max_depth,
        .max_tokens = max_tokens,
    };

    var tw = TapeWriter{
        .rec = rec,
        .cap = cap,
        .count = 0,
        .doc = data,
        .n = n,
        .prev_stop = 0,
        .refuse_reason = 0,
        .refuse_offset = 0,
        .any_hi = nquote != 0 and hasNoncharByte(data, n),
    };

    var err: LoadsError = undefined;
    const r = walk(data, win, n, ep, k, xp, nxp, scratch, scratch_bytes, &lim, &tw, &err);

    if (r == result_ok) {
        out.status = status_ok;
        out.count = tw.count;
    } else if (r == result_invalid) {
        out.status = status_invalid;
        out.reason = rejectOf(err.reason);
        out.offset = err.offset;
        if (out.reason == reject_unexpected_byte)
            out.found = if (err.offset < n) data[@intCast(err.offset)] else 0
        else if (out.reason == reject_bad_literal)
            out.lit = literalOf(data, n, err.offset);
    } else if (r == result_limit) {
        if (err.reason == reason_depth_exceeded) {
            out.status = status_depth_exceeded;
            out.offset = err.offset;
        } else {
            out.status = status_out_of_capacity;
            out.offset = err.offset;
        }
    } else if (r == result_aborted) {
        if (tw.refuse_reason != 0) {
            // The writer's own policy refusal, made before the walk's verdict
            // could be reached.
            out.status = status_invalid;
            out.reason = tw.refuse_reason;
            out.offset = tw.refuse_offset;
        } else {
            // The sink aborted only because the caller under-staged `rec`.
            out.status = status_out_of_capacity;
            out.offset = err.offset;
        }
    } else {
        out.status = status_no_memory;
    }

    free(raw);
    return out.status;
}

comptime {
    // The C headers' layouts are the ABI; a change here is a change at the
    // staging's boundary, not a local detail.
    if (@sizeOf(TapeOutcome) != 48) @compileError("tape_outcome is not six 64-bit words");
    if (@sizeOf(S1Carry) != 24) @compileError("s1_carry layout");
    if (@sizeOf(S1Masks) != 48) @compileError("s1_masks layout");
    if (@sizeOf(LoadsLimits) != 24) @compileError("loads_limits layout");
    if (@sizeOf(LoadsError) != 16) @compileError("loads_error layout");
    @export(&tape, .{ .name = "leanllvm_json_tape" });
}
