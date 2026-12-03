//! The stock-Zig side of the differential suite.
//!
//! The body under test is not in this file: `generated/pushrec_body.zig` is
//! written by `build.sh` from the pinned Lean-LLVM file, byte for byte, and
//! its four-line hash is checked against `source-verification/pin.env` before
//! the build. This file supplies the same allocations, canaries, frame guards,
//! and observation lines as the Lean runner, reads `differential/cases.tsv`
//! at run time, and calls the extracted body.

const std = @import("std");
const pinned = @import("generated/pushrec_body.zig");

/// A tape word the writer must not touch.
const canary: u64 = 0xDEADBEEFCAFEF00D;
/// Every case uses an eight-word tape.
const capacity_words = 8;
const max_cases = 64;

const Kind = enum { defined, excluded };
const Reason = enum { none, room, field_bound, span };

const Case = struct {
    name: []const u8,
    tag: u64,
    start: u64,
    stop: u64,
    count0: u64,
    capacity: u64,
    prefix: [capacity_words]u64 = @splat(0),
    prefix_len: usize = 0,
    kind: Kind,
    reason: Reason,
};

const Fields = struct {
    parts: [9][]const u8 = undefined,
    len: usize = 0,
};

const Frame = extern struct {
    before: [2]u64,
    count: u64,
    after: [2]u64,
};

fn fail(comptime fmt: []const u8, args: anytype) noreturn {
    std.debug.print("diff_harness: " ++ fmt ++ "\n", args);
    std.process.exit(2);
}

fn parseNum(s: []const u8) u64 {
    if (std.mem.startsWith(u8, s, "0x")) {
        return std.fmt.parseInt(u64, s[2..], 16) catch fail("bad hex number: {s}", .{s});
    }
    return std.fmt.parseInt(u64, s, 10) catch fail("bad decimal number: {s}", .{s});
}

fn splitTabs(line: []const u8, out: *Fields) bool {
    out.len = 0;
    var it = std.mem.splitScalar(u8, line, '\t');
    while (it.next()) |part| {
        if (out.len == out.parts.len) return false;
        out.parts[out.len] = part;
        out.len += 1;
    }
    return true;
}

fn parsePrefix(s: []const u8, c: *Case) void {
    if (std.mem.eql(u8, s, "-")) return;
    var it = std.mem.splitScalar(u8, s, ',');
    while (it.next()) |w| {
        if (c.prefix_len == c.prefix.len) fail("too many prefix words for case {s}", .{c.name});
        c.prefix[c.prefix_len] = parseNum(w);
        c.prefix_len += 1;
    }
}

fn domainReason(tag: u64, start: u64, stop: u64, count0: u64, capacity: u64) Reason {
    if (count0 >= capacity) return .room;
    if (tag >= 16 or start >= (@as(u64, 1) << 30) or stop >= (@as(u64, 1) << 30)) return .field_bound;
    if (!(start < stop)) return .span;
    return .none;
}

fn reasonName(r: Reason) []const u8 {
    return switch (r) {
        .none => "-",
        .room => "room",
        .field_bound => "field-bound",
        .span => "span",
    };
}

fn hex16(w: u64) [16]u8 {
    const digits = "0123456789abcdef";
    var out: [16]u8 = undefined;
    var i: usize = 0;
    while (i < out.len) : (i += 1) {
        const shift: u6 = @intCast(60 - 4 * i);
        out[i] = digits[@intCast((w >> shift) & 0xF)];
    }
    return out;
}

fn printWord(w: u64) void {
    const buf = hex16(w);
    std.debug.print("0x{s}", .{buf[0..]});
}

fn runDefined(c: Case) void {
    var tape: [capacity_words]u64 = @splat(canary);
    const n: usize = @intCast(c.count0);
    var i: usize = 0;
    while (i < n) : (i += 1) tape[i] = c.prefix[i];

    var frame = Frame{
        .before = .{ 0xAAAAAAAAAAAAAAAA, 0xBBBBBBBBBBBBBBBB },
        .count = c.count0,
        .after = .{ 0xCCCCCCCCCCCCCCCC, 0xDDDDDDDDDDDDDDDD },
    };

    pinned.harnessPushRec(&tape, &frame.count, c.tag, c.start, c.stop);

    std.debug.print("case\t{s}\tdefined\toutcome=halted\tcount={d}\twords=", .{ c.name, frame.count });
    for (tape, 0..) |w, idx| {
        if (idx != 0) std.debug.print(",", .{});
        printWord(w);
    }
    std.debug.print("\tframe=", .{});
    const guards = [4]u64{ frame.before[0], frame.before[1], frame.after[0], frame.after[1] };
    for (guards, 0..) |g, idx| {
        if (idx != 0) std.debug.print(",", .{});
        printWord(g);
    }
    std.debug.print("\n", .{});
}

pub fn main() void {
    var buf: [65536]u8 = undefined;
    const io = std.Io.Threaded.global_single_threaded.io();
    const text = std.Io.Dir.cwd().readFile(io, "differential/cases.tsv", &buf) catch |err| {
        std.debug.print("diff_harness: cannot read differential/cases.tsv: {s}\n", .{@errorName(err)});
        std.process.exit(2);
    };

    var cases: [max_cases]Case = undefined;
    var ncases: usize = 0;
    var lines = std.mem.splitScalar(u8, text, '\n');
    while (lines.next()) |raw| {
        var line = raw;
        if (line.len > 0 and line[line.len - 1] == '\r') line = line[0 .. line.len - 1];
        if (line.len == 0) continue;
        if (line[0] == '#') continue;

        var f: Fields = .{};
        if (!splitTabs(line, &f)) fail("malformed row: {s}", .{line});
        if (f.len != 9) fail("row has {d} fields, want 9: {s}", .{ f.len, line });
        if (std.mem.eql(u8, f.parts[0], "name")) continue;
        if (ncases == max_cases) fail("too many cases", .{});

        var c = Case{
            .name = f.parts[0],
            .tag = parseNum(f.parts[1]),
            .start = parseNum(f.parts[2]),
            .stop = parseNum(f.parts[3]),
            .count0 = parseNum(f.parts[4]),
            .capacity = parseNum(f.parts[5]),
            .kind = .defined,
            .reason = .none,
        };
        if (c.capacity != capacity_words)
            fail("case {s}: capacity {d}, want {d}", .{ c.name, c.capacity, capacity_words });
        parsePrefix(f.parts[6], &c);

        const declared =
            if (std.mem.eql(u8, f.parts[7], "defined")) Kind.defined
            else if (std.mem.eql(u8, f.parts[7], "excluded")) Kind.excluded
            else fail("case {s}: kind {s}", .{ c.name, f.parts[7] });

        const computed = domainReason(c.tag, c.start, c.stop, c.count0, c.capacity);
        if ((declared == .excluded) != (computed != .none))
            fail("case {s}: declared {s}, domain says {s}", .{ c.name, f.parts[7], reasonName(computed) });
        if (declared == .excluded) {
            if (!std.mem.eql(u8, f.parts[8], reasonName(computed)))
                fail("case {s}: reason {s}, domain says {s}", .{ c.name, f.parts[8], reasonName(computed) });
        } else {
            if (!std.mem.eql(u8, f.parts[8], "-"))
                fail("case {s}: defined row reason {s}, want -", .{ c.name, f.parts[8] });
            if (c.prefix_len != @as(usize, @intCast(c.count0)))
                fail("case {s}: {d} prefix words, count0 {d}", .{ c.name, c.prefix_len, c.count0 });
        }
        c.kind = declared;
        c.reason = computed;
        cases[ncases] = c;
        ncases += 1;
    }

    if (ncases == 0) fail("no cases in differential/cases.tsv", .{});
    for (cases[0..ncases]) |c| {
        switch (c.kind) {
            .defined => runDefined(c),
            .excluded => std.debug.print("case\t{s}\texcluded\t{s}\n", .{ c.name, reasonName(c.reason) }),
        }
    }
}
