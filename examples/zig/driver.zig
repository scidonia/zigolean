// Stock-Zig reference driver for the Zigolean subset fixtures.
//
// Reads the shared input classes, calls the pinned kernel for the named
// fixture stem, and prints one line per class in the comparison line shape:
//
//   <stem>\t<class>\tret=<v>\tp<idx>=<decimal bytes, comma separated>
//
// `p<idx>` is a slice parameter at the given signature position. Slices are
// backed by fixed buffers seeded with the class bytes, fully initialized; a
// zero-length class passes `buf[0..0]`.

const std = @import("std");

const packNonzero = @import("kernels/packNonzero.zig").packNonzero;
const countNonzero = @import("kernels/countNonzero.zig").countNonzero;
const incrementBytes = @import("kernels/incrementBytes.zig").incrementBytes;

const max_classes = 16;
const max_bytes = 64;

const ClassRow = struct {
    name: []const u8,
    bytes: [max_bytes]u8 = @splat(0),
    len: usize = 0,
};

fn parseInputs(text: []const u8, rows: *[max_classes]ClassRow, count: *usize) !void {
    var lines = std.mem.splitScalar(u8, text, '\n');
    while (lines.next()) |line| {
        if (line.len == 0) continue;
        const tab = std.mem.indexOfScalar(u8, line, '\t') orelse return error.MalformedClassRow;
        if (count.* >= max_classes) return error.TooManyClasses;
        var row = ClassRow{ .name = line[0..tab] };
        const bytes_text = line[tab + 1 ..];
        if (bytes_text.len != 0) {
            var parts = std.mem.splitScalar(u8, bytes_text, ',');
            while (parts.next()) |part| {
                if (row.len >= max_bytes) return error.TooManyBytes;
                row.bytes[row.len] = try std.fmt.parseInt(u8, part, 10);
                row.len += 1;
            }
        }
        rows[count.*] = row;
        count.* += 1;
    }
}

fn printBytes(w: *std.Io.Writer, bytes: []const u8) !void {
    for (bytes, 0..) |b, i| {
        if (i != 0) try w.writeByte(',');
        try w.print("{d}", .{b});
    }
}

fn runPackNonzero(w: *std.Io.Writer, stem: []const u8, rows: []const ClassRow) !void {
    for (rows) |row| {
        const n = row.len;
        var src: [max_bytes]u8 = @splat(0);
        var dst: [max_bytes]u8 = @splat(0);
        @memcpy(src[0..n], row.bytes[0..n]);
        @memcpy(dst[0..n], row.bytes[0..n]);
        const k = packNonzero(src[0..n], dst[0..n]);
        try w.print("{s}\t{s}\tret={d}\tp0=", .{ stem, row.name, k });
        try printBytes(w, src[0..n]);
        try w.writeAll("\tp1=");
        try printBytes(w, dst[0..n]);
        try w.writeByte('\n');
    }
}

fn runCountNonzero(w: *std.Io.Writer, stem: []const u8, rows: []const ClassRow) !void {
    for (rows) |row| {
        const n = row.len;
        var src: [max_bytes]u8 = @splat(0);
        @memcpy(src[0..n], row.bytes[0..n]);
        const k = countNonzero(src[0..n]);
        try w.print("{s}\t{s}\tret={d}\tp0=", .{ stem, row.name, k });
        try printBytes(w, src[0..n]);
        try w.writeByte('\n');
    }
}

fn runIncrementBytes(w: *std.Io.Writer, stem: []const u8, rows: []const ClassRow) !void {
    for (rows) |row| {
        const n = row.len;
        var dst: [max_bytes]u8 = @splat(0);
        @memcpy(dst[0..n], row.bytes[0..n]);
        const k = incrementBytes(dst[0..n]);
        try w.print("{s}\t{s}\tret={d}\tp0=", .{ stem, row.name, k });
        try printBytes(w, dst[0..n]);
        try w.writeByte('\n');
    }
}

pub fn main(init: std.process.Init) !void {
    var args = std.process.Args.Iterator.init(init.minimal.args);
    _ = args.skip();
    const stem = args.next() orelse return error.MissingStem;

    const text = try std.Io.Dir.cwd().readFileAlloc(
        init.io,
        "tests/fixtures/inputs.tsv",
        init.gpa,
        std.Io.Limit.limited(1 << 20),
    );
    defer init.gpa.free(text);

    var rows: [max_classes]ClassRow = undefined;
    var count: usize = 0;
    try parseInputs(text, &rows, &count);
    const classes = rows[0..count];

    var out_buffer: [4096]u8 = undefined;
    var stdout = std.Io.File.stdout().writer(init.io, &out_buffer);
    const w = &stdout.interface;

    if (std.mem.eql(u8, stem, "packNonzero")) {
        try runPackNonzero(w, stem, classes);
    } else if (std.mem.eql(u8, stem, "countNonzero")) {
        try runCountNonzero(w, stem, classes);
    } else if (std.mem.eql(u8, stem, "incrementBytes")) {
        try runIncrementBytes(w, stem, classes);
    } else {
        return error.UnknownStem;
    }

    try w.flush();
}
