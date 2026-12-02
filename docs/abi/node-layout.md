# Node record layout at the pinned x86-64 SysV ABI

The admitted record is

```zig
const Node = extern struct { payload: u32, next: ?*Node };
```

`extern struct` keeps declaration order and uses the target C ABI, so the record
has the layout of the equivalent C structure. The pinned Zig driver reports
clang target `x86_64-unknown-linux6.18.64-gnu2.44.0`.

## Layout table

| Field | Type | Offset | Size | Align |
| --- | --- | ---: | ---: | ---: |
| `payload` | `u32` | 0 | 4 | 4 |
| padding | — | 4 | 4 | — |
| `next` | `?*Node` | 8 | 8 | 8 |
| record | `Node` | 0 | 16 | 8 |

The four bytes between the payload and `next` exist because the successor field
is 8-aligned; the record size is a multiple of the record alignment. A record
pointer and the optional pointer both occupy eight bytes and are 8-aligned.

`Zigolean/Surface/Record.lean` defines these values and their arithmetic
relations. `Zigolean/Artifact/Pointer/ABI.lean` aliases them for the artifact
evidence (`payloadOffset`/`payloadSize`/`payloadAlign` = 0/4/4,
`nextOffset`/`nextSize`/`nextAlign` = 8/8/8, `recordSize`/`recordAlign` = 16/8,
`pointerSize` = 8, `nullAddress` = 0) and proves each alias equal to the
corresponding `Zigolean.Surface.Record` definition. Those equalities are
definitional reflection, not a new layout axiom: the independent checks are the
C and Zig probes below and the emitted body's offset census.

## Pointer encoding

- Null is address 0, encoded as the eight all-zero bytes: `natToBytes 0 8 =
  [0, 0, 0, 0, 0, 0, 0, 0]`.
- A placed pointer is the little-endian eight-byte encoding of the target
  address `base(alloc) + offset`, where the placement supplies the allocation
  base and the location supplies the intra-allocation offset.
- The decoded address is read back as an unsigned 64-bit value; the node record
  pointer and the optional pointer use the same width and alignment.

## C probe

`tests/native/node_abi.c` declares the equivalent C structure, refuses any other
layout with `_Static_assert`, and prints the measured values. The build
targets C11:

```c
_Static_assert(sizeof(struct Node) == 16, "record size");
_Static_assert(offsetof(struct Node, payload) == 0, "payload offset");
_Static_assert(offsetof(struct Node, next) == 8, "next offset");
_Static_assert(_Alignof(struct Node) == 8, "record alignment");
_Static_assert(sizeof(void *) == 8, "pointer size");
```

Its output is exactly:

```
payload=0 next=8 size=16 align=8 ptr=8
```

`tests/native/harness.c` carries the same static assertions, so a layout change
fails the native build before any fixture runs.

## Zig probe

`tests/native/node_layout.zig` declares the same `extern struct` and checks the
layout at compile time:

- field offsets, sizes and alignments: `payload` 0/4/4 and `next` 8/8/8;
- record size 16 and alignment 8;
- `*Node` and `?*Node` size 8;
- the null optional pointer's bit pattern is zero.

The checks are `comptime` assertions, so a mismatch is a compile error rather
than a runtime report. `main` is empty.

## Emitted body use of the offsets

The packaged body (`Zigolean/Artifact/Pointer/Module.lean`) is the emitted
`reverse`. Its field-address block computes each node's successor address with
`getelementptr i8, ptr %r1, i64 8` — the ABI `nextOffset` — once for the load of
the old link and once for the store of the new link. `Zigolean/Artifact/Pointer/ABI.lean`
restates the body's instruction census with the ABI's `nextOffset` in both
addresses, so a change to the body's field offset fails that module at compile
time.

The rendered IR writes `align 1` on the pointer load and store. The record
layout is 8-aligned and the harness allocates with 8-aligned `calloc`, but the
printer emits the weakest alignment LLVM admits because the internal IR carries
no load/store alignment field; `align 1` promises no more than the model does.
x86-64 permits unaligned scalar access, so the native run does not depend on a
stronger alignment claim. This is a backend assumption recorded here, not a
kernel fact.
