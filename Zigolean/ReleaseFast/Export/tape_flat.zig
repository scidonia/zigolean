// tape_flat.zig -- the whole-document staging producer
// `leanllvm_json_tape_flat_zig`, in Zig.
//
// This is `kernel/json/tape_flat.c` at the pinned native revision (Lean-LLVM
// 89250da) under the build the scored lane uses: the caller stages the whole
// tape when `cap >= n` and `max_tokens >= n`, otherwise the committed producer
// `leanllvm_json_tape` is called unchanged; the input bound and the byte-order
// mark are checked before staging; one allocation holds `ent`, `ep`, `xp`, the
// walk's scratch and the padded window; the block loop builds each entry word,
// the escape list is gated on the block's backslash/control words, the last
// partial block is clamped, `entryAuto` writes the position stream, eight `n`
// slots terminate it, the noncharacter prefilter scans the document, the UTF-8
// verdict is the pinned unit's, and the production Zig walk consumes the
// staged stream.
//
// The scored build's flag choices are reproduced with one substitution:
// `FLAT_INLINE_S1` makes the scored build inline `s1f_masks`, while this port
// calls `leanllvm_json_s1_masks` once per block.  That call-for-inline
// substitution is an observed cost of the port, not identical codegen.
// `FLAT_ESCLIST_GATE` is the escape-list gate, `FLAT_ASCII_UTF8_SKIP` the ASCII
// probe that skips the whole-document validation, `FLAT_EMIT_AUTO` the
// whole-array batch, `FLAT_EMPTY_WALK` the list-empty walk instance, and
// `FLAT_EMIT_POS8` is off.  The probe's OR word
// is why the quote accumulator (`nquote`) has no reader here: the scored
// branch derives `any_hi` from the probe, not from the quotes.
//
// The stages defined outside this unit are named in the extern block:
// `leanllvm_json_s1_masks` is `Export/tape_s1.zig`'s (`s1_zig.o`), the UTF-8
// verdict is `Export/tape_utf8.zig`'s (`utf8_zig.o`), the committed fallback
// is `Export/tape_fallback.zig`'s (`fallback_zig.o`), and the Zig walk's own
// helpers are `Export/tape_helpers.zig`'s (`helpers_zig.o`).  The
// escape-position list is likewise not a pinned C stage: it is
// `Export/tape_escape.zig`'s (`escape_zig.o`), and the expander the fallback's
// walk reaches lives in `fallback_zig.o`.  The entry
// producer is `tape_entry.zig`'s; `leanllvm_json_entry_table` runs once through
// this unit's ready word and `leanllvm_json_entry_auto` is one call over the
// whole `ent` array, so this object holds no second table and no second ready
// word.
//
// The outcome mapping, the window geometry, the sentinel region, the
// `tw_has_nonchar_byte` test and the `tape_utf8_tail_complete` test are
// `tape_flat.c`'s; the latter two are header statics there, so they are
// transcribed here.  Nothing here is a proof; the differential runner is the
// evidence.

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

/// `TAPE_INPUT_BOUND`: a record holds 30-bit offsets.
const input_bound: u64 = (1 << 30) - 1;

const status_ok: u64 = 0;
const status_invalid: u64 = 1;
const status_input_too_long: u64 = 2;
const status_depth_exceeded: u64 = 3;
const status_out_of_capacity: u64 = 4;
const status_no_memory: u64 = 5;

const reject_none: u64 = 0;
const reject_unexpected_byte: u64 = 2;
const reject_bad_literal: u64 = 3;
const reject_noncharacter: u64 = 9;
const reject_byte_order_mark: u64 = 16;

// `loads_reason`, `tape_sink.h`.  The numbers are not the `tape_reject_of`
// image: the mapping is by name, so both sets are spelled out.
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

/// `stage2.c`'s decoder slack: the expander's run copies write at most this
/// far past the decoded extent.
const us_slack: u64 = 64;

const pad_before: u64 = 3;
const pad_after: u64 = 128;

/// Sentinels past the counted stream: the walk reads at most two consecutive
/// slots after its last real entry, `entry_b8` reserves seven past its own
/// count, so eight are inside `ep`'s slack.
const flat_sentinels: u64 = 8;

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
extern fn leanllvm_json_utf8(b: [*]const u8, n: u64, ungated: c_int) u64;
extern fn leanllvm_json_tape(
    data: [*]const u8,
    n: u64,
    max_input: u64,
    max_depth: u64,
    max_tokens: u64,
    rec: [*]u64,
    cap: u64,
    out: *TapeOutcome,
) u64;

extern fn leanllvm_json_entry_auto(ent: [*]const u64, blk0: u64, nblk: u64, out: [*]u32, k: u64) u64;
extern fn leanllvm_json_entry_table(dst: [*]u32) void;

extern fn leanllvm_json_zig_walk_val_nopol(
    doc: [*]const u8,
    win: [*]const u8,
    n: u64,
    ep: [*]const u32,
    xp: [*]const u32,
    nxp: u64,
    any_hi: c_int,
    scratch: [*]u8,
    lim: *const LoadsLimits,
    rec: [*]u64,
    count: *u64,
    refuse_reason: *u64,
    refuse_offset: *u64,
    err: *LoadsError,
) c_int;
extern fn leanllvm_json_zig_walk_val_pol(
    doc: [*]const u8,
    win: [*]const u8,
    n: u64,
    ep: [*]const u32,
    xp: [*]const u32,
    nxp: u64,
    any_hi: c_int,
    scratch: [*]u8,
    lim: *const LoadsLimits,
    rec: [*]u64,
    count: *u64,
    refuse_reason: *u64,
    refuse_offset: *u64,
    err: *LoadsError,
) c_int;
extern fn leanllvm_json_zig_walk_empty(
    doc: [*]const u8,
    win: [*]const u8,
    n: u64,
    ep: [*]const u32,
    xp: [*]const u32,
    nxp: u64,
    any_hi: c_int,
    scratch: [*]u8,
    lim: *const LoadsLimits,
    rec: [*]u64,
    count: *u64,
    refuse_reason: *u64,
    refuse_offset: *u64,
    err: *LoadsError,
) c_int;

extern fn malloc(size: usize) ?*anyopaque;
extern fn free(ptr: ?*anyopaque) void;

/// `flat_pos8_tab`/`flat_pos8_ready`: `entry_auto` reads the entry unit's
/// static table, which only `entry_table` fills, so it runs once here through
/// a caller buffer this unit never reads again.
var entry_table_ready: bool = false;
var entry_table_fill: [256 * 8]u32 = undefined;

fn ensureEntryTable() void {
    if (!@atomicLoad(bool, &entry_table_ready, .acquire)) {
        leanllvm_json_entry_table(&entry_table_fill);
        @atomicStore(bool, &entry_table_ready, true, .release);
    }
}

/// `tape_native.c`'s check: the document's final character is complete; the
/// block scan accepted, so the bytes before the final lead are valid.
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

/// `tw_has_nonchar_byte`: every noncharacter's UTF-8 encoding holds 0xB7 or
/// 0xBF, and a document without either byte needs no per-body policy scan.
fn hasNoncharByte(p: [*]const u8, n: u64) bool {
    var i: u64 = 0;
    while (i + 32 <= n) : (i += 32) {
        const v = @as(*align(1) const @Vector(32, u8), @ptrCast(p + @as(usize, @intCast(i)))).*;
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

/// `tape_reject_of`: the walk's reason as `Reject`'s constructor number.
fn rejectOf(r: c_int) u64 {
    return switch (r) {
        reason_unexpected_end => 1,
        reason_unexpected_byte => reject_unexpected_byte,
        reason_bad_literal => reject_bad_literal,
        reason_bad_number => 4,
        reason_unterminated_string => 5,
        reason_bad_escape => 6,
        reason_bad_utf8 => 7,
        reason_unpaired_surrogate => 8,
        reason_noncharacter => reject_noncharacter,
        reason_control_character => 10,
        reason_expected_colon => 11,
        reason_expected_comma => 12,
        reason_expected_close_bracket => 13,
        reason_expected_close_brace => 14,
        reason_trailing_data => 15,
        reason_byte_order_mark => reject_byte_order_mark,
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

fn tapeFlatZig(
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

    // The general ABI stays the committed entry's: a call that cannot stage
    // the whole tape is the committed producer's, before any staging.
    if (cap < n or max_tokens < n)
        return leanllvm_json_tape(data, n, max_input, max_depth, max_tokens, rec, cap, out);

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

    const nblk = (n + 63) >> 6;
    const ep_words = nblk * 64 + 8;
    const xp_words = nblk * 64 + 72;
    const ent_words = nblk + 8;
    const scratch_bytes = n + us_slack;
    const window_bytes = pad_before + n + pad_after;
    const bytes = (ep_words + xp_words) * 4 + ent_words * 8 + scratch_bytes + window_bytes + 32;
    if (bytes > @as(u64, std.math.maxInt(usize))) {
        out.status = status_no_memory;
        return out.status;
    }

    const raw = malloc(@intCast(bytes)) orelse {
        out.status = status_no_memory;
        return out.status;
    };
    const mem: [*]u8 = @ptrCast(raw);

    // One allocation, each region sixteen-byte aligned, `ent` `ep` `xp`
    // scratch window in that order; the `+32` above is the alignment slop.
    var at: usize = (@intFromPtr(mem) + 15) & ~@as(usize, 15);
    const ent: [*]u64 = @ptrFromInt(at);
    at += @intCast(ent_words * 8);
    at = (at + 15) & ~@as(usize, 15);
    const ep: [*]u32 = @ptrFromInt(at);
    at += @intCast(ep_words * 4);
    at = (at + 15) & ~@as(usize, 15);
    const xp: [*]u32 = @ptrFromInt(at);
    at += @intCast(xp_words * 4);
    const scratch: [*]u8 = @ptrFromInt(at);
    at += @intCast(scratch_bytes);
    const window: [*]u8 = @ptrFromInt(at);
    const win: [*]const u8 = window + pad_before;

    @memset(window[0..pad_before], 0);
    @memset(window[@intCast(pad_before + n)..@intCast(pad_before + n + pad_after)], 0);
    @memcpy(window[@intCast(pad_before)..@intCast(pad_before + n)], data[0..@intCast(n)]);

    var sc = S1Carry{ .esc_open = 0, .esc_ppar = 0, .im_carry = 0 };
    var prev_s: u64 = 0;
    var xcarry = [2]u64{ 0, 0 };
    var nxp: u64 = 0;
    var ascii_or: @Vector(32, u8) = @splat(0);

    var i: u64 = 0;
    while (i < nblk) : (i += 1) {
        const p = win + @as(usize, @intCast(i << 6));
        const v0 = @as(*align(1) const @Vector(32, u8), @ptrCast(p)).*;
        const v1 = @as(*align(1) const @Vector(32, u8), @ptrCast(p + 32)).*;
        ascii_or |= v0 | v1;

        var m: S1Masks = undefined;
        leanllvm_json_s1_masks(p, &sc, &m);

        const s = ~(m.quote | m.delim | m.in_string | m.ws);
        var e = m.quote | (m.delim & ~m.in_string);
        e |= s & ~((s << 1) | prev_s);
        prev_s = s >> 63;
        const lim64 = n - (i << 6);
        if (lim64 < 64) e &= (@as(u64, 1) << @intCast(lim64)) - 1;
        ent[@intCast(i)] = e;

        // A block with neither a control byte nor a backslash cannot add a
        // position, and the list's carries fall to zero on the same
        // condition; the call is then pure overhead.
        if ((m.backslash | m.ctl) != 0) {
            leanllvm_json_escape_list(
                m.backslash,
                m.ctl,
                m.in_string,
                i,
                xp,
                &nxp,
                &xcarry,
            );
        } else {
            xcarry[0] = 0;
            xcarry[1] = 0;
        }
    }

    ensureEntryTable();
    const k = leanllvm_json_entry_auto(ent, 0, nblk, ep, 0);

    // The inline classifier's OR of every loaded lane: an all-ASCII document
    // is a valid UTF-8 prefix by construction.
    const or_byte: u8 = @reduce(.Or, ascii_or);
    const ascii_doc = (or_byte & 0x80) == 0;

    if (!ascii_doc) {
        if (leanllvm_json_utf8(win, n, 0) != 0 or !utf8TailComplete(win, n)) {
            free(raw);
            out.status = status_invalid;
            out.reason = reason_bad_utf8;
            out.offset = n;
            return out.status;
        }
    }

    // The stream's end is a byte, not an empty array: every slot the walk can
    // still read past the last entry names the document's zero padding.
    var s: u64 = 0;
    while (s < flat_sentinels) : (s += 1) ep[@intCast(k + s)] = @as(u32, @truncate(n));

    const lim = LoadsLimits{
        .max_input_bytes = max_input,
        .max_depth = max_depth,
        .max_tokens = max_tokens,
    };
    // 0xB7 and 0xBF are high bytes, so an all-ASCII document cannot hold one
    // and the document scan is not needed.
    const any_hi = !ascii_doc and hasNoncharByte(data, n);

    var err: LoadsError = undefined;
    var count: u64 = 0;
    var refuse_reason: u64 = 0;
    var refuse_offset: u64 = 0;
    var r: c_int = undefined;
    // The empty list is the whole condition for the body work: when stage 1
    // added no position, no body holds a byte the expander treats specially.
    // It is built policy-free, so a document the noncharacter scan must see
    // takes the guarding walk.
    if (nxp == 0 and !any_hi) {
        r = leanllvm_json_zig_walk_empty(data, win, n, ep, xp, nxp, 0, scratch, &lim, rec, &count, &refuse_reason, &refuse_offset, &err);
    } else if (any_hi) {
        r = leanllvm_json_zig_walk_val_pol(data, win, n, ep, xp, nxp, 1, scratch, &lim, rec, &count, &refuse_reason, &refuse_offset, &err);
    } else {
        r = leanllvm_json_zig_walk_val_nopol(data, win, n, ep, xp, nxp, 0, scratch, &lim, rec, &count, &refuse_reason, &refuse_offset, &err);
    }

    if (r == 0) {
        out.status = status_ok;
        out.count = count;
    } else if (r == 1) {
        out.status = status_invalid;
        out.reason = rejectOf(err.reason);
        out.offset = err.offset;
        if (out.reason == reject_unexpected_byte)
            out.found = if (err.offset < n) data[@intCast(err.offset)] else 0
        else if (out.reason == reject_bad_literal)
            out.lit = literalOf(data, n, err.offset);
    } else if (r == 2) {
        if (err.reason == reason_depth_exceeded) {
            out.status = status_depth_exceeded;
            out.offset = err.offset;
        } else {
            out.status = status_out_of_capacity;
            out.offset = err.offset;
        }
    } else if (r == 3) {
        if (refuse_reason != 0) {
            out.status = status_invalid;
            out.reason = refuse_reason;
            out.offset = refuse_offset;
        } else {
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
    // walk's boundary, not a local detail.
    if (@sizeOf(TapeOutcome) != 48) @compileError("tape_outcome is not six 64-bit words");
    if (@sizeOf(S1Carry) != 24) @compileError("s1_carry layout");
    if (@sizeOf(S1Masks) != 48) @compileError("s1_masks layout");
    if (@sizeOf(LoadsLimits) != 24) @compileError("loads_limits layout");
    if (@sizeOf(LoadsError) != 16) @compileError("loads_error layout");
    @export(&tapeFlatZig, .{ .name = "leanllvm_json_tape_flat_zig" });
}
