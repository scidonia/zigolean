// tape_s1.zig -- the stage-1 classification masks `leanllvm_json_s1_masks`,
// in Zig.
//
// This is `kernel/json/s1_block.c`'s wrapper around the measured classifier in
// `s1_block_impl.h` at the pinned native revision (Lean-LLVM 89250da): two
// unaligned 32-byte loads, the six mask words and the three-word carry
// (`esc_open`, `esc_ppar`, `im_carry`).  The caller stages 64 readable bytes at
// `p`; the unit makes no alignment demand.
//
// The measured `pshufb` table pair is replaced by the byte sets it tests.  The
// AND of the two nibble tables has its low six bits set exactly for the six
// structural bytes `{ } [ ] , :` and its top two bits set exactly for space,
// tab, newline and carriage return, so `delim` and `ws` are elementwise
// compares and a bitcast of the resulting lane vector.  `ctl` is the unsigned
// compare against 0x1F.  The escaped-quote derivation is the pinned
// `s1f_escaped` text unchanged; the prefix XOR is the carry-less product with
// all ones, written as six shifts; `im_carry` is the sign mask of the in-string
// word, as the pinned text computes it.  Nothing here is a proof; the
// differential runner is the evidence.

/// `s1_block.h`'s carry words.
const S1Carry = extern struct {
    esc_open: u64,
    esc_ppar: u64,
    im_carry: u64,
};

/// `s1_block.h`'s six mask words, in struct order.
const S1Masks = extern struct {
    quote: u64,
    delim: u64,
    in_string: u64,
    ws: u64,
    backslash: u64,
    ctl: u64,
};

const V32 = @Vector(32, u8);

/// The lanes of a 32-byte vector equal to `x`, one bit per lane.
fn eqMask(v: V32, x: u8) u32 {
    return @bitCast(v == @as(V32, @splat(x)));
}

/// The structural bytes: `{ } [ ] , :`.
fn delimMask(v: V32) u32 {
    const set = (v == @as(V32, @splat('{'))) |
        (v == @as(V32, @splat('}'))) |
        (v == @as(V32, @splat('['))) |
        (v == @as(V32, @splat(']'))) |
        (v == @as(V32, @splat(','))) |
        (v == @as(V32, @splat(':')));
    return @bitCast(set);
}

/// The whitespace bytes: space, tab, newline, carriage return.
fn wsMask(v: V32) u32 {
    const set = (v == @as(V32, @splat(' '))) |
        (v == @as(V32, @splat('\t'))) |
        (v == @as(V32, @splat('\n'))) |
        (v == @as(V32, @splat('\r')));
    return @bitCast(set);
}

/// The control bytes, `v <= 0x1F`.
fn ctlMask(v: V32) u32 {
    return @bitCast(v <= @as(V32, @splat(0x1F)));
}

/// Join the two 32-lane words into one 64-lane word, low half first.
fn join(lo: u32, hi: u32) u64 {
    return @as(u64, lo) | (@as(u64, hi) << 32);
}

/// `s1f_prefix_xor`: the prefix parity of `x`, the carry-less product with all
/// ones over 64 lanes.
fn prefixXor(x0: u64) u64 {
    var x = x0;
    x ^= x << 1;
    x ^= x << 2;
    x ^= x << 4;
    x ^= x << 8;
    x ^= x << 16;
    x ^= x << 32;
    return x;
}

/// `s1f_escaped`: the escaped-lane mask from the backslash mask and the
/// incoming run carry.  A run whose first lane is `s` and last lane is `e`
/// escapes the lane after it exactly when `e + 1 - s` is odd, so adding the
/// run's start bit to the backslash mask carries through the run and marks
/// that lane; the sums are separated by the start's parity, because a carry
/// stops on the non-backslash lane after a run.  A run that opens in the
/// previous block has its start parity in `open & ppar`, which also gives lane
/// zero's boundary escape.  The carry out of bit 63 of the odd-class sum is
/// the outgoing run parity.
fn escaped(bs: u64, open: *u64, ppar: *u64) u64 {
    const even_lanes: u64 = 0x5555555555555555;
    const odd_open = open.* & ppar.*;
    const starts = bs & ~(bs << 1);
    const alt = even_lanes ^ odd_open;
    const even_class = starts & alt;
    const odd_class = starts ^ even_class;
    const notbs = ~bs;
    const sum_even = bs +% even_class;
    const sum_odd = bs +% odd_class;
    const esc = ((sum_even & notbs) & ~even_lanes) |
        ((sum_odd & notbs) & even_lanes) |
        (odd_open & (notbs & 1));
    ppar.* = @intFromBool(sum_odd < bs);
    open.* = bs >> 63;
    return esc;
}

fn s1Masks(p: [*]const u8, carry: *S1Carry, out: *S1Masks) callconv(.c) void {
    const v0 = @as(*align(1) const V32, @ptrCast(p)).*;
    const v1 = @as(*align(1) const V32, @ptrCast(p + 32)).*;

    var qm = join(eqMask(v0, '"'), eqMask(v1, '"'));
    const bm = join(eqMask(v0, '\\'), eqMask(v1, '\\'));
    const ctl = join(ctlMask(v0), ctlMask(v1));
    const sm = join(delimMask(v0), delimMask(v1));
    const ws = join(wsMask(v0), wsMask(v1));

    qm &= ~escaped(bm, &carry.esc_open, &carry.esc_ppar);
    const im = prefixXor(qm) ^ carry.im_carry;
    carry.im_carry = @bitCast(@as(i64, @bitCast(im)) >> 63);

    out.* = .{
        .quote = qm,
        .delim = sm,
        .in_string = im,
        .ws = ws,
        .backslash = bm,
        .ctl = ctl,
    };
}

comptime {
    // The C header's layouts are the ABI; a change here is a change at the
    // staging's boundary, not a local detail.
    if (@sizeOf(S1Carry) != 24) @compileError("s1_carry is not three 64-bit words");
    if (@sizeOf(S1Masks) != 48) @compileError("s1_masks is not six 64-bit words");
    @export(&s1Masks, .{ .name = "leanllvm_json_s1_masks" });
}
