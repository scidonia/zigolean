// tape_entry.zig -- the entry unit's five public entry points, in Zig.
//
// This is `kernel/json/entry.c` at the pinned native revision (Lean-LLVM
// 89250da): the POS8 table and its initialiser, the POS8, B8 and B3 position
// kernels, the per-block `auto` emitter, and `leanllvm_json_entry_table`.
// Every emitter writes the same position stream -- the positions of the set
// lanes of each `ent` word, in block order, each as
// `(uint32_t)((blk0 + i) << 6) + lane` -- and differs only in the stores it
// makes.  `auto` hands a block to POS8 at thirteen or more set lanes and to B3
// below that.
//
// The ABI is `entry.h`'s.  `ent` is read and not written; bytes of `out`
// outside `[k, k' + 8)` are not written, where `k` is the incoming cursor and
// `k'` the returned one.  POS8 and `auto` read the unit's table and trap when
// it has not been filled by `leanllvm_json_entry_table`; B8 and B3 read no
// table.
//
// The stream, the block bases, the cursor advances and the table contents are
// `entry.c`'s, and so are the physical stores: POS8 writes eight lanes per mask
// byte, B8 eight fixed slots below its count, and B3 three slots then four.
// The table is built at comptime because it is a constant; the exported
// initialiser fills the caller's 8 KiB from it and sets the ready word, exactly
// as `xl_pos8_init` does.

const auto_pos8_min: u64 = 13;

var pos8_ready: bool = false;

fn pos8Init() void {
    if (!@atomicLoad(bool, &pos8_ready, .acquire))
        @atomicStore(bool, &pos8_ready, true, .release);
}

fn pos8Row(m: u8) [8]u32 {
    var row: [8]u32 = [8]u32{ 0, 0, 0, 0, 0, 0, 0, 0 };
    var o: usize = 0;
    var t: u8 = 0;
    while (t < 8) : (t += 1) {
        if ((m >> @intCast(t)) & 1 != 0) {
            row[o] = t;
            o += 1;
        }
    }
    return row;
}

const pos8_table: [256][8]u32 = blk: {
    @setEvalBranchQuota(10000);
    var tab: [256][8]u32 = undefined;
    var m: usize = 0;
    while (m < 256) : (m += 1) tab[m] = pos8Row(@intCast(m));
    break :blk tab;
};

// One 32-byte store per mask byte through the byte table, advancing by the
// byte's own population.  The slots past the population are left for the next
// store to overwrite, or are never read.
fn emitPos8Block(m: u64, base: u32, o: [*]u32) u64 {
    if (m == 0) return 0;
    var out = o;
    var b: usize = 0;
    while (b < 8) : (b += 1) {
        const x: u8 = @truncate(m >> @intCast(8 * b));
        const add: u32 = base +% @as(u32, @intCast(8 * b));
        const row: @Vector(8, u32) = @bitCast(pos8_table[x]);
        const v: @Vector(8, u32) = row +% @as(@Vector(8, u32), @splat(add));
        @as(*align(1) @Vector(8, u32), @ptrCast(out)).* = v;
        out += @as(usize, @popCount(x));
    }
    return @popCount(m);
}

// Eight fixed tzcnt/blsr slots, then a scalar tail above eight lanes.
fn emitB8Block(m: u64, base: u32, o: [*]u32) u64 {
    const n: u64 = @popCount(m);
    if (n == 0) return 0;
    var c = m;
    var out = o;
    var slot: usize = 0;
    while (slot < 8) : (slot += 1) {
        out[slot] = base +% @as(u32, @intCast(@ctz(c)));
        c &= c -% 1;
    }
    if (n <= 8) return n;
    out += 8;
    var k: u64 = 8;
    while (c != 0) {
        out[0] = base +% @as(u32, @intCast(@ctz(c)));
        out += 1;
        k += 1;
        c &= c -% 1;
    }
    return k;
}

// Three fixed slots, four more above three lanes, and a scalar tail above
// seven: the sparse-document shape.  The tail is a counted scalar walk, the
// shape the measured build's `unroll(disable)` pragma keeps.
fn emitB3Block(m: u64, base: u32, o: [*]u32) u64 {
    const n: u64 = @popCount(m);
    if (n == 0) return 0;
    var c = m;
    var out = o;
    var slot: usize = 0;
    while (slot < 3) : (slot += 1) {
        out[slot] = base +% @as(u32, @intCast(@ctz(c)));
        c &= c -% 1;
    }
    if (n <= 3) return n;
    while (slot < 7) : (slot += 1) {
        out[slot] = base +% @as(u32, @intCast(@ctz(c)));
        c &= c -% 1;
    }
    if (n <= 7) return n;
    out += 7;
    var k: u64 = 7;
    while (c != 0) {
        out[0] = base +% @as(u32, @intCast(@ctz(c)));
        out += 1;
        k += 1;
        c &= c -% 1;
    }
    return k;
}

// The shared block loop: one mask word per block, the base
// `(uint32_t)((blk0 + i) << 6)`, and the cursor threaded through.
fn emitPos8(ent: [*]const u64, blk0: u64, nblk: u64, out: [*]u32, k0: u64) u64 {
    var k = k0;
    var i: u64 = 0;
    while (i < nblk) : (i += 1) {
        const m = ent[@intCast(i)];
        if (m == 0) continue;
        const base: u32 = @truncate((blk0 + i) << 6);
        k += emitPos8Block(m, base, out + @as(usize, @intCast(k)));
    }
    return k;
}

fn emitB8(ent: [*]const u64, blk0: u64, nblk: u64, out: [*]u32, k0: u64) u64 {
    var k = k0;
    var i: u64 = 0;
    while (i < nblk) : (i += 1) {
        const m = ent[@intCast(i)];
        if (m == 0) continue;
        const base: u32 = @truncate((blk0 + i) << 6);
        k += emitB8Block(m, base, out + @as(usize, @intCast(k)));
    }
    return k;
}

fn emitB3(ent: [*]const u64, blk0: u64, nblk: u64, out: [*]u32, k0: u64) u64 {
    var k = k0;
    var i: u64 = 0;
    while (i < nblk) : (i += 1) {
        const m = ent[@intCast(i)];
        if (m == 0) continue;
        const base: u32 = @truncate((blk0 + i) << 6);
        k += emitB3Block(m, base, out + @as(usize, @intCast(k)));
    }
    return k;
}

// A block is handed to the emitter whose measured cost is lowest at its own
// popcount: B3 below thirteen set lanes, POS8 at thirteen and above.
fn emitAuto(ent: [*]const u64, blk0: u64, nblk: u64, out: [*]u32, k0: u64) u64 {
    var k = k0;
    var i: u64 = 0;
    while (i < nblk) : (i += 1) {
        const m = ent[@intCast(i)];
        if (m == 0) continue;
        const base: u32 = @truncate((blk0 + i) << 6);
        if (@popCount(m) >= auto_pos8_min)
            k += emitPos8Block(m, base, out + @as(usize, @intCast(k)))
        else
            k += emitB3Block(m, base, out + @as(usize, @intCast(k)));
    }
    return k;
}

// POS8 reads the unit's static table, so its wrapper checks the ready word
// before the kernel can read it: an unfilled table would emit a well-formed
// stream of wrong positions.  B8 reads no table and needs no check; `auto`
// reads it and carries the same obligation as POS8.
fn entryPos8(ent: [*]const u64, blk0: u64, nblk: u64, out: [*]u32, k: u64) callconv(.c) u64 {
    if (!@atomicLoad(bool, &pos8_ready, .acquire)) @trap();
    return emitPos8(ent, blk0, nblk, out, k);
}

fn entryB8(ent: [*]const u64, blk0: u64, nblk: u64, out: [*]u32, k: u64) callconv(.c) u64 {
    return emitB8(ent, blk0, nblk, out, k);
}

fn entryB3(ent: [*]const u64, blk0: u64, nblk: u64, out: [*]u32, k: u64) callconv(.c) u64 {
    return emitB3(ent, blk0, nblk, out, k);
}

fn entryAuto(ent: [*]const u64, blk0: u64, nblk: u64, out: [*]u32, k: u64) callconv(.c) u64 {
    if (!@atomicLoad(bool, &pos8_ready, .acquire)) @trap();
    return emitAuto(ent, blk0, nblk, out, k);
}

// Fill the caller's 256 x 8 uint32_t (8 KiB) from the unit's own table,
// initialising it first if the process has not.
fn entryTable(dst: [*]u32) callconv(.c) void {
    pos8Init();
    var m: usize = 0;
    while (m < 256) : (m += 1) {
        var t: usize = 0;
        while (t < 8) : (t += 1) dst[m * 8 + t] = pos8_table[m][t];
    }
}

comptime {
    @export(&entryPos8, .{ .name = "leanllvm_json_entry_pos8" });
    @export(&entryB8, .{ .name = "leanllvm_json_entry_b8" });
    @export(&entryB3, .{ .name = "leanllvm_json_entry_b3" });
    @export(&entryAuto, .{ .name = "leanllvm_json_entry_auto" });
    @export(&entryTable, .{ .name = "leanllvm_json_entry_table" });
}
