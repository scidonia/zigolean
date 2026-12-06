/* fake_producer.c -- the synthetic producer for the public entry's decode
   fallback control.

   `leanllvm_json_tape_native` is the adapter's symbol; only one definition may
   be linked into an executable.  The release executable links the archive's
   real `tape_abi_zig.o`; the control executable links this object instead.
   Every call returns a header-only refusal object with

     status 1 (invalid), reason 3 (badLiteral), offset 0, found 0,
     literal selector 2 (`false`)

   so that `decodeNativeOut` takes its reference-replay branch, finds that the
   reference accepts `{}`, and must return `producerRefusal 1 3 0 0 2`.

   The input object is owned by the callee and released here; the returned
   object is owned by the caller, as `tape_abi.c` documents. */
#include <lean/lean.h>
#include <stdint.h>

#define FAKE_HEADER_BYTES 16u

LEAN_EXPORT lean_obj_res leanllvm_json_tape_native(lean_obj_arg input,
                                                   uint64_t max_input,
                                                   uint64_t max_depth,
                                                   uint64_t max_tokens) {
    lean_object *out;
    uint8_t *dst;

    (void)max_input;
    (void)max_depth;
    (void)max_tokens;

    out = lean_alloc_sarray(1, FAKE_HEADER_BYTES, FAKE_HEADER_BYTES);
    dst = lean_sarray_cptr(out);
    ((uint64_t *)(void *)dst)[0] =
        (uint64_t)1u | ((uint64_t)3u << 8) | ((uint64_t)0u << 16) |
        ((uint64_t)2u << 24);
    ((uint64_t *)(void *)dst)[1] = 0u;
    lean_sarray_set_size(out, FAKE_HEADER_BYTES);

    lean_dec(input);
    return out;
}
