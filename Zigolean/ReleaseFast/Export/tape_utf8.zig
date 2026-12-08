// tape_utf8.zig -- the UTF-8 validity word `leanllvm_json_utf8`, in Zig.
//
// This is `kernel/json/utf8.c`'s document stage at the pinned native revision
// (Lean-LLVM 89250da): the Keiser-Lemire table DFA over the caller's staged
// window, the unit's two block paths, and its document-end rule.
//
// The caller stages three zero bytes before `b` and zero padding to the
// 64-byte boundary after it; the block count is `(n + 63) / 64`, so `n` is the
// length of the byte string this body scans.  Per position `i` the structural
// word is `T1[win[i-1] & 0xF] & T2[win[i-1] >> 4] & T3[win[i] >> 4]` and the
// required-continuation word is `0x80 & (sat(win[i-2] - 0x60) |
// sat(win[i-3] - 0x70))`; any non-zero `sc ^ must` byte over the document is
// an error.  `ungated` selects the two block paths: the gated one skips a
// block when neither it nor the block before it holds a byte with bit 7 set.
//
// A `C0`, `C1` or `F5..FF` at the last scanned position is reported one
// position later, which a full 64-byte block does not evaluate, so the tail
// rule restores it.  When `n % 64 == 0` there is no position past the last
// document byte and a truncated final `C2-F4` is accepted; otherwise the zero
// padding supplies that position and a truncated character is rejected.
// Nothing here is a proof; the differential runner is the evidence.

/// `kl_t1`: indexed by the low nibble of the byte one position back.
const t1 = [32]u8{
    0xe7, 0xa3, 0x83, 0x83, 0x8b, 0xcb, 0xcb, 0xcb,
    0xcb, 0xcb, 0xcb, 0xcb, 0xcb, 0xdb, 0xcb, 0xcb,
    0xe7, 0xa3, 0x83, 0x83, 0x8b, 0xcb, 0xcb, 0xcb,
    0xcb, 0xcb, 0xcb, 0xcb, 0xcb, 0xdb, 0xcb, 0xcb,
};

/// `kl_t2`: indexed by the high nibble of the byte one position back.
const t2 = [32]u8{
    0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02,
    0x80, 0x80, 0x80, 0x80, 0x21, 0x01, 0x15, 0x49,
    0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02,
    0x80, 0x80, 0x80, 0x80, 0x21, 0x01, 0x15, 0x49,
};

/// `kl_t3`: indexed by the high nibble of the current byte.
const t3 = [32]u8{
    0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01,
    0xe6, 0xae, 0xba, 0xba, 0x01, 0x01, 0x01, 0x01,
    0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01,
    0xe6, 0xae, 0xba, 0xba, 0x01, 0x01, 0x01, 0x01,
};

fn satSub(x: u8, y: u8) u8 {
    return if (x > y) x - y else 0;
}

/// One 64-byte block's OR of `sc ^ must`, the previous three bytes read from
/// the caller's window at `p-1`, `p-2` and `p-3`.
fn blockErr(p: [*]const u8) u8 {
    const p1 = p - 1;
    const p2 = p - 2;
    const p3 = p - 3;
    var any: u8 = 0;
    var j: usize = 0;
    while (j < 64) : (j += 1) {
        const v = p[j];
        const b1 = p1[j];
        const b2 = p2[j];
        const b3 = p3[j];
        const sc = t1[@as(usize, b1 & 0x0F)] &
            t2[@as(usize, b1 >> 4)] &
            t3[@as(usize, v >> 4)];
        const must: u8 = 0x80 & (satSub(b2, 0x60) | satSub(b3, 0x70));
        any |= sc ^ must;
    }
    return any;
}

fn utf8(b: [*]const u8, n: u64, ungated: c_int) callconv(.c) u64 {
    const nb = (n + 63) / 64;
    var any: u8 = 0;
    var prev_ascii = true;
    var bi: u64 = 0;
    while (bi < nb) : (bi += 1) {
        const p = b + @as(usize, @intCast(bi << 6));
        if (ungated != 0) {
            any |= blockErr(p);
        } else {
            var or_byte: u8 = 0;
            var j: usize = 0;
            while (j < 64) : (j += 1) or_byte |= p[j];
            const ascii = (or_byte & 0x80) == 0;
            if (!(ascii and prev_ascii)) any |= blockErr(p);
            prev_ascii = ascii;
        }
    }
    var err: u64 = @intFromBool(any != 0);
    if (n != 0 and (n & 63) == 0) {
        const last = b[@intCast(n - 1)];
        if ((last & 0xFE) == 0xC0 or last >= 0xF5) err |= 1;
    }
    return err;
}

comptime {
    @export(&utf8, .{ .name = "leanllvm_json_utf8" });
}
