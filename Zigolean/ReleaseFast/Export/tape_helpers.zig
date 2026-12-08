// tape_helpers.zig -- the three primitives the pinned Zig walk calls, in Zig.
//
// The production walk (`kernel/json/zig/walk.zig`, built as `walk_fast.o`)
// declares five `llzig_*` externs and references three: `llzig_body_scan`,
// `llzig_gap_recover` and `llzig_validate_body`.  They were
// `kernel/json/zig/c_helpers.c`'s wrappers, each building its own `OdCur`/`Err`
// and calling the pinned text -- `tape_bodyscan.h`'s `tw_body_scan`,
// `stage2.c`'s `od_gap_recover` at `IXP = identity`, and that file's own
// transcription of `tape_flat_walk.c`'s `flat_validate_body` at
// `FLAT_BODYVAL_TABLE=1`.  This unit is those three bodies, transcribed.  The
// two helpers the walk does not call are not defined here: `llzig_string_body`
// is the expander's entry and `llzig_source_offset` has no referrer in the
// built walk.
//
// The C wrappers crossed only primitives, so the signatures are the walk's own
// extern declarations, not a struct layout.  Nothing here is a proof; the
// differential runner is the evidence for the delivered stream, and the
// standalone equivalence harness measures these three functions directly.

/// `tape_bodyscan.h`'s two verdict bits.
const body_noncharacter: c_uint = 1;
const body_surrogate: c_uint = 2;

/// `loads_reason`, `tape_sink.h`.  Only the values the walk reads are spelled
/// out.
const reason_bad_escape: c_int = 6;
const reason_unpaired_surrogate: c_int = 8;
const reason_control_character: c_int = 9;
const reason_noncharacter: c_int = 16;

/// `stage2.c`'s `is_ws`.
fn isWs(c: u8) bool {
    return c == ' ' or c == '\n' or c == '\r' or c == '\t';
}

/// A code point in `U+FDD0..FDEF` or in the low plane's `FFFE`/`FFFF` pair.
fn isNoncharacter(cp: u32) bool {
    return (cp >= 0xFDD0 and cp <= 0xFDEF) or (cp & 0xFFFE) == 0xFFFE;
}

/// `tape_bodyscan.h`'s `tw_body_scan`, scalar.  The pinned vector arm only
/// skips to the first byte `>= 0xED` within a full block and the scalar tail
/// reaches the same index, so one byte-at-a-time loop is the same scan.  A
/// surrogate ends the scan wherever it sits; a noncharacter before it is still
/// reported with it, and only the first one is recorded.
fn bodyScan(p: [*]const u8, n: u64, nc: *u64, sur: *u64) callconv(.c) c_uint {
    var found: c_uint = 0;
    var i: u64 = 0;
    sur.* = ~@as(u64, 0);
    nc.* = 0;
    while (i < n) {
        while (i < n and p[@intCast(i)] < 0xED) i += 1;
        if (i >= n) break;
        const c = p[@intCast(i)];
        if (c == 0xED) {
            // A high surrogate's second byte is 0xA0..0xBF.
            if (i + 1 < n and p[@intCast(i + 1)] >= 0xA0 and
                p[@intCast(i + 1)] <= 0xBF)
            {
                sur.* = i;
                return found | body_surrogate;
            }
            i += 3;
        } else if (c < 0xF0) {
            // 0xEE..0xEF: a three-byte lead.
            if (i + 2 < n) {
                const cp: u32 = (@as(u32, c & 0x0F) << 12) |
                    (@as(u32, p[@intCast(i + 1)] & 0x3F) << 6) |
                    @as(u32, p[@intCast(i + 2)] & 0x3F);
                if (isNoncharacter(cp) and (found & body_noncharacter) == 0) {
                    nc.* = i;
                    found |= body_noncharacter;
                }
            }
            i += 3;
        } else if (c < 0xF5) {
            // 0xF0..0xF4: a four-byte lead.
            if (i + 3 < n) {
                const cp: u32 = (@as(u32, c & 0x07) << 18) |
                    (@as(u32, p[@intCast(i + 1)] & 0x3F) << 12) |
                    (@as(u32, p[@intCast(i + 2)] & 0x3F) << 6) |
                    @as(u32, p[@intCast(i + 3)] & 0x3F);
                if (cp >= 0xD800 and cp <= 0xDFFF) {
                    sur.* = i;
                    return found | body_surrogate;
                }
                if (isNoncharacter(cp) and (found & body_noncharacter) == 0) {
                    nc.* = i;
                    found |= body_noncharacter;
                }
            }
            i += 4;
        } else {
            // 0xF5..0xFF is not a UTF-8 lead; a validated body never holds one,
            // and a one-byte step keeps the loop total.
            i += 1;
        }
    }
    return found;
}

/// `stage2.c`'s `num_scan`: the RFC 8259 number grammar, reported as its
/// verdict and the first offending index inside `p`.  The C walk's caller
/// reads exactly those two things from `num_fast` and discards the value, and
/// the tiers `num_fast` declines are re-read by this grammar, so the value is
/// not computed here.
fn numScan(p: [*]const u8, n: u64, err: *u64) bool {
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

/// `stage2.c`'s `lit_check`: `p[0..n)` against a literal, with the first
/// mismatching index reported, and a short or long spelling reported at the
/// shared prefix length.
fn litCheck(p: [*]const u8, n: u64, lit: []const u8, err: *u64) bool {
    const ln: u64 = @intCast(lit.len);
    const m: u64 = if (n < ln) n else ln;
    var i: u64 = 0;
    while (i < m) : (i += 1) {
        if (p[@intCast(i)] != lit[@intCast(i)]) {
            err.* = i;
            return false;
        }
    }
    if (n != ln) {
        err.* = m;
        return false;
    }
    return true;
}

/// `stage2.c`'s `od_gap_recover` at `IXP = identity`: a scalar that ended at
/// `pos` is re-checked over its first-whitespace extent with the number or
/// literal grammar, and the first byte of anything after the gap's whitespace
/// is a second token.  The scope's `Err` becomes `*has_err`/`*err_off`: both
/// are 0 when nothing was refused.
fn gapRecover(
    b: [*]const u8,
    n: u64,
    ix: [*]const u32,
    nix: u64,
    k: u64,
    pos: u64,
    has_err: *c_int,
    err_off: *u64,
) callconv(.c) void {
    has_err.* = 0;
    err_off.* = 0;
    // The walk passes `nix = ~0` and its `ix` carries `n` as the sentinel, so
    // this is the scalar's end either way.
    const ip: u64 = if (k < nix) ix[@intCast(k)] else n;
    var ee: u64 = pos;
    while (ee < ip and !isWs(b[@intCast(ee)])) ee += 1;
    if (ee == ip) return; // no internal whitespace
    const ch = b[@intCast(pos)];
    if (ch == '-' or (ch >= '0' and ch <= '9')) {
        var ei: u64 = 0;
        if (!numScan(b + @as(usize, @intCast(pos)), ee - pos, &ei)) {
            has_err.* = 1;
            err_off.* = pos + ei;
            return;
        }
    } else {
        const lit: []const u8 = switch (ch) {
            't' => "true",
            'f' => "false",
            'n' => "null",
            else => {
                has_err.* = 1;
                err_off.* = pos;
                return;
            },
        };
        var ei: u64 = 0;
        if (!litCheck(b + @as(usize, @intCast(pos)), ee - pos, lit, &ei)) {
            has_err.* = 1;
            err_off.* = pos + ei;
            return;
        }
    }
    var s2: u64 = ee;
    while (s2 < ip and isWs(b[@intCast(s2)])) s2 += 1;
    has_err.* = 1;
    err_off.* = s2;
}

/// `llzig_hexv`: one table load per digit instead of three range tests.  An
/// invalid digit is 0xFF, and the OR of four valid nibbles is at most 0x0F.
const hexv: [256]u8 = blk: {
    var t: [256]u8 = @splat(0xFF);
    for ('0'..'9' + 1) |d| t[d] = @intCast(d - '0');
    for ('a'..'f' + 1) |d| t[d] = @intCast(d - 'a' + 10);
    for ('A'..'F' + 1) |d| t[d] = @intCast(d - 'A' + 10);
    break :blk t;
};

/// `llzig_simplev`: the eight one-character escapes, by the escaped byte.
const simplev: [256]u8 = blk: {
    var t: [256]u8 = @splat(0);
    t['"'] = 1;
    t['\\'] = 1;
    t['/'] = 1;
    t['b'] = 1;
    t['f'] = 1;
    t['n'] = 1;
    t['r'] = 1;
    t['t'] = 1;
    break :blk t;
};

/// The four hex digits of a `\uXXXX` escape.
fn hex4(q: [*]const u8, out: *u32) bool {
    const a: u32 = hexv[q[0]];
    const b: u32 = hexv[q[1]];
    const c: u32 = hexv[q[2]];
    const d: u32 = hexv[q[3]];
    if ((a | b | c | d) > 15) return false;
    out.* = (a << 12) | (b << 8) | (c << 4) | d;
    return true;
}

/// The validate-only body validator: `c_helpers.c`'s transcription of
/// `tape_flat_walk.c`'s `flat_validate_body` at `FLAT_BODYVAL_TABLE=1`, the
/// scored lane's configuration.  The tape carries the source span rather than a
/// decoded body, so the escape-position list names every byte of the body that
/// needs visiting and the rest are skipped without copying.  Returns 1 for a
/// valid body, 0 with `*reason`/`*off` for a refused one, and advances `*xj`
/// exactly as the C form does -- including the extra increment that skips a
/// joined surrogate pair's second list entry.
fn validateBody(
    win: [*]const u8,
    quote: u32,
    close: u32,
    xp: [*]const u32,
    xj: *u64,
    nxp: u64,
    reason: *c_int,
    off: *u64,
) callconv(.c) c_int {
    const pos0: u64 = @as(u64, quote) + 1;
    const endp: u64 = @as(u64, close);
    const p = win + @as(usize, @intCast(pos0));
    const len: u64 = endp -% pos0;
    var k = xj.*;
    while (k < nxp) {
        const q: u64 = xp[@intCast(k)];
        if (q >= endp) break;
        k += 1;
        const b: u64 = q - pos0;
        if (p[@intCast(b)] < 0x20) {
            reason.* = reason_control_character;
            off.* = q;
            xj.* = k;
            return 0;
        }
        if (p[@intCast(b)] != '\\' or b + 1 >= len) {
            reason.* = reason_bad_escape;
            off.* = q;
            xj.* = k;
            return 0;
        }
        const c1 = p[@intCast(b + 1)];
        if (simplev[c1] != 0) continue;
        if (c1 != 'u' or b + 6 > len) {
            reason.* = reason_bad_escape;
            off.* = q;
            xj.* = k;
            return 0;
        }
        var cp: u32 = undefined;
        if (!hex4(p + @as(usize, @intCast(b + 2)), &cp)) {
            reason.* = reason_bad_escape;
            off.* = q;
            xj.* = k;
            return 0;
        }
        if (cp >= 0xD800 and cp <= 0xDBFF) {
            var joined = false;
            if (b + 12 <= len and p[@intCast(b + 6)] == '\\' and
                p[@intCast(b + 7)] == 'u')
            {
                var lo: u32 = undefined;
                if (hex4(p + @as(usize, @intCast(b + 8)), &lo) and
                    lo >= 0xDC00 and lo <= 0xDFFF)
                {
                    cp = 0x10000 + ((cp - 0xD800) << 10) + (lo - 0xDC00);
                    joined = true;
                    k += 1; // the pair's second list entry
                }
            }
            if (!joined) {
                reason.* = reason_unpaired_surrogate;
                off.* = q;
                xj.* = k;
                return 0;
            }
        } else if (cp >= 0xDC00 and cp <= 0xDFFF) {
            reason.* = reason_unpaired_surrogate;
            off.* = q;
            xj.* = k;
            return 0;
        }
        if ((cp >= 0xFDD0 and cp <= 0xFDEF) or (cp & 0xFFFF) == 0xFFFE or
            (cp & 0xFFFF) == 0xFFFF)
        {
            reason.* = reason_noncharacter;
            off.* = q;
            xj.* = k;
            return 0;
        }
    }
    xj.* = k;
    return 1;
}

comptime {
    // `walk.zig`'s extern declarations are the ABI; a change here is a change
    // at the walk's boundary.
    @export(&bodyScan, .{ .name = "llzig_body_scan" });
    @export(&gapRecover, .{ .name = "llzig_gap_recover" });
    @export(&validateBody, .{ .name = "llzig_validate_body" });
}
