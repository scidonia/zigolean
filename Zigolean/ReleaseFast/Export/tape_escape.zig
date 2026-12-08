// tape_escape.zig -- the escape-position list `leanllvm_json_escape_list`,
// in Zig.
//
// This is `kernel/json/escape.c`'s list half at the pinned native revision
// (Lean-LLVM 89250da): `xl_lanes` and `xl_emit` under the unit's ABI.  One
// 64-byte block's classifier words (`bs`, `ctl`, `im`) and the two-word carry
// become the positions at `xp`, counted by `*xn`, that the walk's body
// validator visits.  The list-driven expander
// (`leanllvm_json_escape_expand`) is not part of this unit: it is the general
// walk's decoder, reached through `zig/c_helpers.c`'s `s2_string_body`, not the
// scored validate-only walk's.
//
// The stream, the carry update and the block base are `escape.c`'s.  The C
// emitter also writes an eight-slot reserve past `*xn`; no consumer reads
// those slots, so this unit writes only the counted positions and advances
// the count by their number, which is the same stream and count.

/// `xl_lanes`: the escaped positions of one block, masked to in-string bytes.
/// `pb` and `ps` are the two-word carry: whether the last byte is a backslash,
/// and whether that backslash starts an escape.
fn lanes(bs: u64, ctl: u64, im: u64, pb: *u64, ps: *u64) u64 {
    const prevb = pb.*;
    const prevs = ps.*;
    const starts = bs & ~((bs << 1) | prevb);
    var e = starts;
    if ((bs & 1) & prevb != 0)
        e |= if (prevs != 0) (bs & 2) else 1;
    {
        const cont = bs & (bs << 1);
        e |= (e << 2) & cont;
        e |= (e << 2) & cont;
        // A run longer than five backslashes finishes here.  Only enter when
        // the step would add a bit that is not already in `e`.
        if (((e << 2) & cont & ~e) != 0) {
            var old: u64 = undefined;
            while (true) {
                old = e;
                e |= (e << 2) & cont;
                if (e == old) break;
            }
        }
    }
    pb.* = bs >> 63;
    ps.* = (e >> 63) & (bs >> 63);
    return (ctl | e) & im;
}

/// `xl_emit`: append the set lanes of `esc` as `base | lane`, in increasing
/// lane order, and advance the count by their number.
fn emit(esc: u64, base: u32, out: [*]u32, k: *u64) void {
    if (esc == 0) return;
    const pc: u64 = @popCount(esc);
    const o = out + @as(usize, @intCast(k.*));
    var c = esc;
    var j: usize = 0;
    while (j < pc) : (j += 1) {
        o[j] = base | @as(u32, @intCast(@ctz(c)));
        c &= c - 1;
    }
    k.* += pc;
}

fn escapeList(
    bs: u64,
    ctl: u64,
    im: u64,
    blk0: u64,
    xp: [*]u32,
    xn: *u64,
    carry: [*]u64,
) callconv(.c) void {
    const esc = lanes(bs, ctl, im, &carry[0], &carry[1]);
    emit(esc, @truncate(blk0 << 6), xp, xn);
}

comptime {
    @export(&escapeList, .{ .name = "leanllvm_json_escape_list" });
}
