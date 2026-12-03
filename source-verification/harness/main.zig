// pushRec native harness.
//
// The body under test is not in this file: `generated/pushrec_body.zig` is
// written by `generate.sh` from the pinned Lean-LLVM file, byte for byte, and
// that file's hash is checked against `../pin.env` before the build.  This
// file supplies the allocations, the scalars, the observations and the three
// mismatch controls.
//
// No differential comparison happens here: the harness exercises the pinned
// writer body on its own.  The Zigolean side of the differential suite belongs
// to the caller-proof item.

const std = @import("std");
const pinned = @import("generated/pushrec_body.zig");

/// A word the writer must not touch.
const canary: u64 = 0xDEADBEEFCAFEF00D;
/// The first initialized prefix word; word `i` is `prefix_base +% i`.
const prefix_base: u64 = 0x0123456789ABCDEF;
/// The largest offset a record field holds: thirty bits.
const field_max: u64 = 0x3FFFFFFF;

const Case = struct {
    name: []const u8,
    /// Where the case comes from: a call site, or a synthetic boundary.
    site: []const u8,
    tag: u64,
    start: u64,
    stop: u64,
    /// The count cell's value before the call; the prefix has this many words.
    count0: u64,
};

const cases = [_]Case{
    .{ .name = "open-object", .site = "kernel/json/zig/walk.zig:453", .tag = 2, .start = 10, .stop = 11, .count0 = 2 },
    .{ .name = "close-object-empty", .site = "kernel/json/zig/walk.zig:511", .tag = 3, .start = 40, .stop = 41, .count0 = 2 },
    .{ .name = "colon", .site = "kernel/json/zig/walk.zig:538", .tag = 5, .start = 60, .stop = 61, .count0 = 2 },
    .{ .name = "close-object-after-value", .site = "kernel/json/zig/walk.zig:553", .tag = 3, .start = 70, .stop = 71, .count0 = 2 },
    .{ .name = "comma", .site = "kernel/json/zig/walk.zig:559", .tag = 4, .start = 55, .stop = 56, .count0 = 2 },
    .{ .name = "empty-prefix", .site = "synthetic empty prefix", .tag = 2, .start = 1, .stop = 2, .count0 = 0 },
    .{ .name = "max-fields", .site = "synthetic field boundary", .tag = 10, .start = field_max, .stop = field_max, .count0 = 1 },
};

/// `TapePacked.enc tag start stop` / `TW_REC`, written independently of the
/// pinned body so the body's word is checked, not recomputed from it.
fn recordWord(tag: u64, start: u64, stop: u64) u64 {
    return tag | (start << 4) | (stop << 34);
}

fn prefixWord(i: u64) u64 {
    return prefix_base +% i;
}

const MismatchKind = enum { none, slot, count, prefix, canary, frame };

const Mismatch = struct {
    kind: MismatchKind = .none,
    index: usize = 0,
    observed: u64 = 0,
    expected: u64 = 0,

    fn isNone(m: Mismatch) bool {
        return m.kind == .none;
    }
};

const Frame = struct {
    before: [2]u64,
    count: u64,
    after: [2]u64,
};

const Run = struct {
    mismatch: Mismatch = .{},
    count: u64 = 0,
};

fn runCase(c: Case, expected_delta: u64, tamper_first_canary: bool, tamper_frame: bool) Run {
    var tape: [8]u64 = undefined;
    var i: usize = 0;
    while (i < tape.len) : (i += 1) tape[i] = canary;
    i = 0;
    while (i < c.count0) : (i += 1) tape[i] = prefixWord(i);

    var frame = Frame{
        .before = .{ 0xAAAAAAAAAAAAAAAA, 0xBBBBBBBBBBBBBBBB },
        .count = c.count0,
        .after = .{ 0xCCCCCCCCCCCCCCCC, 0xDDDDDDDDDDDDDDDD },
    };

    pinned.harnessPushRec(&tape, &frame.count, c.tag, c.start, c.stop);

    // Controls 2 and 3 tamper after the call and before any comparison.
    if (tamper_frame) frame.after[0] ^= 0x100;
    if (tamper_first_canary) tape[c.count0 + 1] ^= 0x100;

    var out = Run{ .count = frame.count };

    if (frame.count != c.count0 + 1) {
        out.mismatch = .{ .kind = .count, .observed = frame.count, .expected = c.count0 + 1 };
        return out;
    }
    i = 0;
    while (i < c.count0) : (i += 1) {
        if (tape[i] != prefixWord(i)) {
            out.mismatch = .{ .kind = .prefix, .index = i, .observed = tape[i], .expected = prefixWord(i) };
            return out;
        }
    }
    // Guard order: 0 before[0], 1 before[1], 2 after[0], 3 after[1].
    const guard_expected = [4]u64{
        0xAAAAAAAAAAAAAAAA, 0xBBBBBBBBBBBBBBBB,
        0xCCCCCCCCCCCCCCCC, 0xDDDDDDDDDDDDDDDD,
    };
    const guard_actual = [4]u64{ frame.before[0], frame.before[1], frame.after[0], frame.after[1] };
    i = 0;
    while (i < guard_expected.len) : (i += 1) {
        if (guard_actual[i] != guard_expected[i]) {
            out.mismatch = .{
                .kind = .frame,
                .index = i,
                .observed = guard_actual[i],
                .expected = guard_expected[i],
            };
            return out;
        }
    }

    // Control 1's tamper: the expected packed word differs in its low bit.
    const want = recordWord(c.tag, c.start, c.stop) +% expected_delta;
    if (tape[c.count0] != want) {
        out.mismatch = .{ .kind = .slot, .index = c.count0, .observed = tape[c.count0], .expected = want };
        return out;
    }
    i = c.count0 + 1;
    while (i < tape.len) : (i += 1) {
        if (tape[i] != canary) {
            out.mismatch = .{ .kind = .canary, .index = i, .observed = tape[i], .expected = canary };
            return out;
        }
    }
    return out;
}

fn report(prefix: []const u8, c: Case, m: Mismatch) void {
    std.debug.print("{s} {s} ({s}): kind={s} index={d} observed=0x{x} expected=0x{x}\n", .{
        prefix, c.name, c.site, @tagName(m.kind), m.index, m.observed, m.expected,
    });
}

pub fn main() !void {
    var failures: usize = 0;

    for (cases) |c| {
        const r = runCase(c, 0, false, false);
        if (!r.mismatch.isNone()) {
            report("FAIL positive", c, r.mismatch);
            failures += 1;
        }
    }

    // Control 1: a changed expected packed word must be observed as a slot
    // mismatch that names the first differing word.
    {
        const c = cases[0];
        const r = runCase(c, 1, false, false);
        if (r.mismatch.kind != .slot) {
            std.debug.print("FAIL control word: kind={s}, want slot\n", .{@tagName(r.mismatch.kind)});
            failures += 1;
        } else {
            report("control word: caught", c, r.mismatch);
        }
    }

    // Control 2: a changed frame guard byte must be observed as the first
    // differing guard word; after[0] is guard index 2.
    {
        const c = cases[4];
        const r = runCase(c, 0, false, true);
        if (r.mismatch.kind != .frame or r.mismatch.index != 2) {
            std.debug.print("FAIL control frame: kind={s} index={d}, want frame index=2\n", .{
                @tagName(r.mismatch.kind), r.mismatch.index,
            });
            failures += 1;
        } else {
            report("control frame: caught", c, r.mismatch);
        }
    }

    // Control 3: a changed tape word outside the slot must be observed as the
    // first differing canary word.
    {
        const c = cases[4];
        const r = runCase(c, 0, true, false);
        if (r.mismatch.kind != .canary or r.mismatch.index != c.count0 + 1) {
            std.debug.print("FAIL control canary: kind={s} index={d}, want canary index={d}\n", .{
                @tagName(r.mismatch.kind), r.mismatch.index, c.count0 + 1,
            });
            failures += 1;
        } else {
            report("control canary: caught", c, r.mismatch);
        }
    }

    if (failures != 0) {
        std.debug.print("FAIL {d} check(s)\n", .{failures});
        std.process.exit(1);
    }
    std.debug.print("OK {d} cases, 3 controls\n", .{cases.len});
}
