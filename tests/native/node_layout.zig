// The Zig layout probe for the admitted record.
//
// `extern struct` keeps declaration order and the target C ABI, so the
// comptime assertions below pin the same offsets, sizes, alignments and
// all-zero null encoding the Lean ABI module and the C probe record. They fail
// the Zig compile, not a runtime check.

const Node = extern struct {
    payload: u32,
    next: ?*Node,
};

comptime {
    if (@offsetOf(Node, "payload") != 0) @compileError("payload offset is not 0");
    if (@sizeOf(@FieldType(Node, "payload")) != 4) @compileError("payload size is not 4");
    if (@alignOf(@FieldType(Node, "payload")) != 4) @compileError("payload alignment is not 4");
    if (@offsetOf(Node, "next") != 8) @compileError("next offset is not 8");
    if (@sizeOf(@FieldType(Node, "next")) != 8) @compileError("next size is not 8");
    if (@alignOf(@FieldType(Node, "next")) != 8) @compileError("next alignment is not 8");
    if (@sizeOf(Node) != 16) @compileError("record size is not 16");
    if (@alignOf(Node) != 8) @compileError("record alignment is not 8");
    if (@sizeOf(*Node) != 8) @compileError("pointer size is not 8");
    if (@sizeOf(?*Node) != 8) @compileError("optional pointer size is not 8");
    const null_bits: usize = @intFromPtr(@as(?*Node, null));
    if (null_bits != 0) @compileError("null encoding is not all-zero");
}

pub fn main() void {}
