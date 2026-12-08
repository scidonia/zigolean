// tape_native.zig -- the Lean export `leanllvm_json_tape_native`, defined in Zig.
//
// The Lean declaration is `LeanLLVM.JSON.nativeTapeRun`
// (`@[extern "leanllvm_json_tape_native"]` in
// `vendor/leanllvm-json/LeanLLVM/JSON/ParseNative.lean`):
//
//     lean_obj_res leanllvm_json_tape_native(lean_obj_arg input,
//                                            uint64_t max_input,
//                                            uint64_t max_depth,
//                                            uint64_t max_tokens)
//
// `input` is the caller's `ByteArray`, owned by this call; the return is a new
// `ByteArray`, owned by the caller.  The returned bytes are
//
//     [0..8)   status | reason << 8 | found << 16 | lit << 24
//     [8..16)  offset
//     [16..)   one little-endian 64-bit record per token, in document order
//
// and the object's size is `16 + 8 * count`, so the records are the object's
// tail and are not copied.  The header's status is `ParseError`'s four
// outcomes (0 ok, 1 invalid, 2 inputTooLong, 3 depthExceeded, 4 outOfCapacity)
// plus 5 for a staging allocation failure; the last is turned into the Lean
// runtime's own out-of-memory panic, because a parse result has no such
// outcome.
//
// This file owns the boundary: the input borrow and its release, the output
// allocation and ownership, the packed header, and the two failure paths.  The
// document work is still the pinned staging unit: `leanllvm_json_tape_flat_zig`
// is `tape_flat.c` compiled with the Zig walk's entry names
// (`-DFLAT_ENTRY_NAME=leanllvm_json_tape_flat_zig`), exactly the producer the
// `TAPE_ABI_ZIG=1` adapter calls.  Nothing here is a proof; the differential
// runner is the evidence.
//
// The Lean object's layout is `lean.h`'s for this pin (4.35.0, mimalloc
// runtime): an eight-byte header, then the scalar-array `m_size` and
// `m_capacity`, then the bytes.  Of the Lean runtime, only
// `lean_alloc_object`, `lean_dec_ref_cold` and
// `lean_internal_panic_out_of_memory` are called; `lean_sarray` is inline in
// the C header, so the field reads and writes are the same instructions spelled
// here.  The object also carries Zig's compiler-rt and panic support (for
// example `getauxval` and `__tls_get_addr`), which the final link resolves the
// same way it does for the pinned walk object.

const std = @import("std");

/// `lean_object`'s header.  `m_cs_sz` belongs to the mimalloc allocator here
/// and is set by `lean_alloc_object`; this file only writes the reference
/// count, the element size and the tag.
const LeanObject = extern struct {
    rc: i32,
    cs_sz: u16,
    other: u8,
    tag: u8,
};

/// `lean_sarray_object`'s fixed part; the element bytes follow it.
const SArray = extern struct {
    header: LeanObject,
    size: usize,
    capacity: usize,
};

/// `tape_native.h`'s `tape_outcome`.
const TapeOutcome = extern struct {
    status: u64,
    reason: u64,
    found: u64,
    lit: u64,
    offset: u64,
    count: u64,
};

const header_bytes: usize = 16;
const record_bytes: usize = 8;

/// `TAPE_INPUT_BOUND`: a record holds 30-bit offsets.
const input_bound: u64 = (1 << 30) - 1;

const status_ok: u64 = 0;
const status_input_too_long: u64 = 2;
const status_no_memory: u64 = 5;

/// `LeanScalarArray`; `m_other` carries the element size, 1 for a `ByteArray`.
const scalar_array_tag: u8 = 248;
const scalar_array_elem_size: u8 = 1;

extern fn lean_alloc_object(size: usize) *LeanObject;
extern fn lean_dec_ref_cold(obj: *LeanObject) void;
extern fn lean_internal_panic_out_of_memory() noreturn;

/// The pinned staging producer: `tape_flat.c` at the Zig walk's entry names.
extern fn leanllvm_json_tape_flat_zig(
    data: [*]const u8,
    n: u64,
    max_input: u64,
    max_depth: u64,
    max_tokens: u64,
    rec: [*]u64,
    cap: u64,
    out: *TapeOutcome,
) u64;

inline fn bytesOf(arr: *SArray) [*]u8 {
    return @ptrFromInt(@intFromPtr(arr) + @sizeOf(SArray));
}

/// `lean_dec_ref`: a scalar is not an object; above one reference the count
/// drops, at one the cold path frees.
fn leanDec(obj: *LeanObject) void {
    if (@intFromPtr(obj) & 1 != 0) return;
    const rc = @atomicLoad(i32, &obj.rc, .seq_cst);
    if (rc > 1) {
        _ = @atomicRmw(i32, &obj.rc, .Sub, 1, .seq_cst);
    } else if (rc != 0) {
        lean_dec_ref_cold(obj);
    }
}

/// `lean_alloc_sarray(1, size, capacity)`: one allocation, header set, the
/// size and capacity fields written, the element bytes uninitialized.  The
/// allocator's own `m_cs_sz` is left as `lean_alloc_object` set it.
fn allocSArray(size: usize, capacity: usize) *SArray {
    const obj = lean_alloc_object(@sizeOf(SArray) + capacity);
    @atomicStore(i32, &obj.rc, 1, .seq_cst);
    obj.other = scalar_array_elem_size;
    obj.tag = scalar_array_tag;
    const arr: *SArray = @ptrCast(@alignCast(obj));
    arr.size = size;
    arr.capacity = capacity;
    return arr;
}

/// One 64-bit word of the packed buffer, native (little-endian) byte order,
/// as the C adapter's `((uint64_t *)dst)[i]` store.
inline fn storeWord(dst: [*]u8, index: usize, word: u64) void {
    const p: *align(1) u64 = @ptrCast(dst + index * record_bytes);
    p.* = word;
}

fn tapeNative(
    input: *LeanObject,
    max_input: u64,
    max_depth: u64,
    max_tokens: u64,
) callconv(.c) *LeanObject {
    const in_arr: *SArray = @ptrCast(@alignCast(input));
    const n: usize = in_arr.size;
    const n64: u64 = @intCast(n);
    const data: [*]const u8 = @ptrFromInt(@intFromPtr(in_arr) + @sizeOf(SArray));

    // The header-only refusal: no record buffer and no producer call.  It is
    // allocated before the input is released, as the pinned adapter does.
    if (n64 > max_input or n64 > input_bound) {
        const out_arr = allocSArray(header_bytes, header_bytes);
        const dst = bytesOf(out_arr);
        storeWord(dst, 0, status_input_too_long);
        storeWord(dst, 1, n64);
        out_arr.size = header_bytes;
        leanDec(input);
        return @ptrCast(out_arr);
    }

    // `cap = n`; the record extent fits a 64-bit `size_t` for every n the
    // bound admits, but the guard stays as the adapter states it.
    const cap: usize = n;
    if (cap > (std.math.maxInt(usize) - header_bytes) / record_bytes)
        lean_internal_panic_out_of_memory();

    const out_arr = allocSArray(header_bytes, header_bytes + record_bytes * cap);
    const dst = bytesOf(out_arr);
    const rec: [*]u64 = @ptrCast(@alignCast(dst + header_bytes));

    var outcome: TapeOutcome = undefined;
    _ = leanllvm_json_tape_flat_zig(
        data,
        n64,
        max_input,
        max_depth,
        max_tokens,
        rec,
        @intCast(cap),
        &outcome,
    );

    // The input is not read after the producer returns.
    leanDec(input);

    if (outcome.status == status_no_memory) lean_internal_panic_out_of_memory();

    const word0 = outcome.status |
        (outcome.reason << 8) |
        (outcome.found << 16) |
        (outcome.lit << 24);
    storeWord(dst, 0, word0);
    storeWord(dst, 1, outcome.offset);
    out_arr.size = header_bytes + record_bytes * @as(usize, @intCast(outcome.count));
    return @ptrCast(out_arr);
}

comptime {
    // The C header's layouts are the ABI; a change here is a change at the
    // Lean boundary, not a local detail.
    if (@sizeOf(LeanObject) != 8) @compileError("lean_object header is not 8 bytes");
    if (@sizeOf(SArray) != 24) @compileError("lean_sarray_object fixed part is not 24 bytes");
    if (@offsetOf(SArray, "size") != 8) @compileError("m_size is not at offset 8");
    if (@offsetOf(SArray, "capacity") != 16) @compileError("m_capacity is not at offset 16");
    if (@sizeOf(TapeOutcome) != 48) @compileError("tape_outcome is not six 64-bit words");

    @export(&tapeNative, .{ .name = "leanllvm_json_tape_native" });
}
