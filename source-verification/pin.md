# S1 source pin: `pushRec` at Lean-LLVM 89250da

This record pins one Lean-LLVM revision and the `pushRec` body at that
revision, and describes a native harness that includes that body from the
pinned file and runs seven cases plus three mismatch controls. It is a source
pin, not a proof and not a differential result.

## Pin

| Field | Value |
| --- | --- |
| Repository | https://github.com/scidonia/lean-llvm |
| Branch | dag/json-perf |
| Commit | 89250da2e85080b0c4aaa4a8da87fc96863eea6c |
| Default checkout | the `LEAN_LLVM_SRC_DEFAULT` value in `pin.env` (`LEAN_LLVM_SRC` overrides) |
| Compiler | Zig 0.17.1 at /nix/store/xjw7i4cqzp4rzknskgxwypzx41yc88rv-zig-0.17.1/bin/zig (`ZIG` overrides) |
| Target | x86_64-linux-gnu, `-mcpu=x86_64_v3+pclmul`, `-O ReleaseFast` |

The pin is a separate external checkout. This repository's own LeanLLVM
dependency is a different revision, `dcfcb07491d200cde9179b59e044a0f49a3db722`
(`lakefile.toml:8`, `lake-manifest.json:11-13`), and this item does not change
it. Nothing in `source-verification/` depends on that dependency.

## Hashes

Every path is relative to the pinned checkout. The manifest is
`source-verification/SHA256SUMS`.

| sha256 | path |
| --- | --- |
| 586c1711907b14525dffd7f5f7637f7f7df5a67ad7446ecab9907ea0a9416845 | kernel/json/zig/walk.zig |
| 0f1b2283ea244415e471ab2ffc5814ac01845df243f3e2b9636c1439290b44b5 | kernel/json/zig/walk_matched.zig |
| e5d6bb3ead763b88095334595d1a1524b5da59d2f4572b1cc2fc12d3658316cd | kernel/json/zig/walk_parity.zig |
| 8a347464952e60002fe9f646b64ae7a498a2bf266175b5b8880db1f8bcbe2394 | kernel/json/zig/c_helpers.c |
| d596449e716fe8578e6a66fc9a3ad1cf6d6989ead28bff2d3b70cb133b8fb49b | kernel/json/zig/diff_driver.c |
| 1f0bdf118300ba283e6398102b2f9955646f9b76a6cdc239dae012ce1d19f5ba | kernel/json/zig/build.sh |
| c598539c9e6a0b83ec4477cc1b4a8392f355fb2f6394557a8ba6ee025d6b9443 | kernel/json/stage2.c |
| 9be4306ba1e25745800872e3bb6ee2f6f565d8a23866b7418b9c3677e9589aed | kernel/json/tape_sink.h |
| 45576d3680a6900b61a1e61bcce4d2a1e964faea7799a8b9497dbbab10a5b0f8 | kernel/json/tape_bodyscan.h |
| e7a30db0da7edf0e0718a747b7264291dc43ea05f47dfddd8ccfc98db5cd0016 | kernel/json/tape_flat.c |
| 409ce2b2ee0e351ca2ab01b30260ac8899cb93bbc6e9d439b6ddf7e73f0705a5 | kernel/json/tape_abi.c |
| c7211931764a6400d2e94cbb87676a730e808086cd82232de3264b550a38014f | kernel/json/tape_native.h |
| 93bb66f320c71406f7cadc133c3c4fe6e5417555d931560b67ef914bd4160b72 | kernel/json/tape_flat_walk.c |
| 9ddd64142b1bd3055c4bde52f280af96ee535abade4a9061419ec8579e187d8b | LeanLLVM/JSON/TapePacked.lean |

The commands, and their observed result (`OK` on all 14 rows):

```bash
root=$(pwd)    # this repository root
cd /tmp/llvm-json
git rev-parse HEAD
sha256sum -c --strict "$root/source-verification/SHA256SUMS"
```

`verify.sh` runs the frozen form, `sha256sum --check --strict` from the pinned
checkout against `source-verification/SHA256SUMS`, after checking that the
checkout's HEAD is the pinned commit.

## The pinned `pushRec` body

Location: `kernel/json/zig/walk.zig:425-428`. The four lines are:

```zig
inline fn pushRec(rec: [*]u64, count: *u64, tag: u64, start: u64, stop: u64) void {
    rec[@intCast(count.*)] = tag | (start << 4) | (stop << 34);
    count.* += 1;
}
```

The sha256 of exactly those four lines (with the trailing newline of line 428,
as `sed -n` emits them) is
`314555796ce2a3d5cc076d91bd88e3c12be93687cbf16be6be52e8255b079055`.

```bash
cd /tmp/llvm-json
sed -n '425,428p' kernel/json/zig/walk.zig
sed -n '425,428p' kernel/json/zig/walk.zig | sha256sum
```

The body writes one packed word at the caller's cursor and advances the count;
it reads no document byte and calls no function.

## Enclosing functions and call sites

All calls in the pinned file, from
`grep -n 'pushRec(' kernel/json/zig/walk.zig`:

| call | function (span) | tag | call form |
| --- | --- | --- | --- |
| walk.zig:453 | valueAtToken (435-484) | TAG_OPEN_OBJECT | `pushRec(rec, count, ...)` |
| walk.zig:464 | valueAtToken (435-484) | TAG_OPEN_ARRAY | `pushRec(rec, count, ...)` |
| walk.zig:511 | objectLoop (497-568) | TAG_CLOSE_OBJECT | `pushRec(rec, &count, ...)` |
| walk.zig:538 | objectLoop (497-568) | TAG_COLON | `pushRec(rec, &count, ...)` |
| walk.zig:553 | objectLoop (497-568) | TAG_CLOSE_OBJECT | `pushRec(rec, &count, ...)` |
| walk.zig:559 | objectLoop (497-568) | TAG_COMMA | `pushRec(rec, &count, ...)` |
| walk.zig:603 | arrayLoop (573-676) | TAG_CLOSE_ARRAY | `pushRec(rec, &count, ...)` |
| walk.zig:624 | arrayLoop (573-676) | TAG_OPEN_OBJECT | `pushRec(rec, &count, ...)` |
| walk.zig:634 | arrayLoop (573-676) | TAG_OPEN_ARRAY | `pushRec(rec, &count, ...)` |
| walk.zig:662 | arrayLoop (573-676) | TAG_CLOSE_ARRAY | `pushRec(rec, &count, ...)` |
| walk.zig:672 | arrayLoop (573-676) | TAG_COMMA | `pushRec(rec, &count, ...)` |
| walk.zig:711 | scalarAt (681-765) | TAG_NUMBER | `pushRec(rec, count, ...)` |
| walk.zig:750 | scalarAt (681-765) | TAG_TRUE | `pushRec(rec, count, ...)` |
| walk.zig:752 | scalarAt (681-765) | TAG_FALSE | `pushRec(rec, count, ...)` |
| walk.zig:755 | scalarAt (681-765) | TAG_NULL | `pushRec(rec, count, ...)` |

The object milestone is the key/value pair: `valueAtToken` opens it at 453,
and `objectLoop` closes an empty object at 511, writes the colon at 538,
closes after a value at 553, and writes the separator at 559. The array
container calls (464, 603, 624, 634, 662, 672) and the scalar calls (711, 750,
752, 755) are recorded for completeness but are outside this milestone.

`valueAtToken` receives `k: *u64` and `count: *u64` as parameters (441-442),
passes `count` directly at 453 and 464, and syncs the count through
`c.tw.count` around the `objectLoop`, `arrayLoop` and `stringValueAt` calls
(455, 466, 478). `scalarAt` takes `count: *u64` (687) and passes it directly
(711, 750, 752, 755). Only `objectLoop` (local at 499) and `arrayLoop` (local
at 575) shadow a local `count` and pass `&count` (511, 538, 553, 559; 603,
624, 634, 662, 672). The pinned body is identical at every call.

## Linked helpers and externs

`walk.zig` declares five C helpers at `kernel/json/zig/walk.zig:110-143`:

| declaration | symbol | definition |
| --- | --- | --- |
| walk.zig:110-121 | llzig_string_body | c_helpers.c:37 |
| walk.zig:122-131 | llzig_gap_recover | c_helpers.c:65 |
| walk.zig:132 | llzig_body_scan | c_helpers.c:93 |
| walk.zig:133 | llzig_source_offset | c_helpers.c:103 |
| walk.zig:134-143 | llzig_validate_body | c_helpers.c:143 |

`c_helpers.c` includes `../tape_bodyscan.h` (line 20), `../tape_sink.h`
(line 21) and `../stage2.c` (line 27, with the stage-2 entry renamed so the
inclusion does not collide with the standalone `stage2.o`).

`pushRec` itself names no extern: its only operations are `@intCast`, bit
shifts and ORs, a pointer store through `rec`, and `count.* += 1`. The extern
surface belongs to the wider walk. The upstream build separately gates
unresolved symbols with the allowlist at `build.sh:199-208`:
`^(llzig_[A-Za-z0-9_]+|memcpy|memset|memmove|abort|write|getauxval|__tls_get_addr|_DYNAMIC|__stack_chk_fail)$`.

## Tape format

The record is one 64-bit word, `tag | start << 4 | stop << 34`:

| bits | field |
| --- | --- |
| 0-3 | kind (`TAG_*`) |
| 4-33 | start, first byte of the token span |
| 34-63 | stop, one past the last byte |

`walk.zig:71-81` defines the kinds: 0 TAG_OPEN_ARRAY, 1 TAG_CLOSE_ARRAY,
2 TAG_OPEN_OBJECT, 3 TAG_CLOSE_OBJECT, 4 TAG_COMMA, 5 TAG_COLON, 6 TAG_NULL,
7 TAG_TRUE, 8 TAG_FALSE, 9 TAG_NUMBER, 10 TAG_STRING. In `walk.zig` the
`TAG_*` constants carry the comment that they are `TapePacked.enc`'s kind and
`tape_native.h`'s record.

In `LeanLLVM/JSON/TapePacked.lean`: `codec` at line 58 (`tagWidth := 4`,
`spanWidth := 30`), `fieldBound` at 61, `fieldBound_lt_two_pow_thirty` at 63,
`enc` at 74, `recWord` at 78, `kindOf` at 81, `startOf` at 84, `stopOf` at 87,
`tokenOf` at 107. `JsonTapeProducer.recWord` is at
`LeanLLVM/JSON/Refinement/JsonTapeProducer.lean:171`, and
`JsonTapeWalkRefine.twRec` is at
`LeanLLVM/JSON/Refinement/JsonTapeWalkRefine.lean:72`.

`kernel/json/tape_native.h:10-23` states the same record; the bit layout is
lines 14-17 and the note that `TapePacked.enc` adds the same shifted fields is
lines 19-21 (the string-span sentence begins on line 21 and runs through line
23). `kernel/json/tape_flat_walk.c:215-217` defines the C macro:

```c
#define TW_REC(tag, start, stop)                                              \
    ((uint64_t)(tag) | ((uint64_t)(start) << 4) | ((uint64_t)(stop) << 34))
```

The fields are disjoint while both offsets are below `2^30`, which is what
`fieldBound_lt_two_pow_thirty` establishes for the Lean codec.

## Build configuration

Observed compiler: `zig version` printed `0.17.1` for the store path above.

The harness build step run by `verify.sh`, after `generate.sh` has written
`generated/pushrec_body.zig`:

```bash
mkdir -p source-verification/harness/out
/nix/store/xjw7i4cqzp4rzknskgxwypzx41yc88rv-zig-0.17.1/bin/zig build-exe \
  source-verification/harness/main.zig \
  -target x86_64-linux-gnu -mcpu=x86_64_v3+pclmul -O ReleaseFast \
  -fPIC -fcompiler-rt \
  -femit-bin=source-verification/harness/out/pushrec_harness
```

The harness includes no C header and links no C object; `-I kernel/json` is
not needed for it.

The upstream build that compiles the same body inside the walk
(`kernel/json/zig/build.sh`):

- Walk object: `build-obj <walk_root> -target x86_64-linux-gnu
  -mcpu=x86_64_v3+pclmul -O ReleaseFast -fPIC -fcompiler-rt -I kernel/json`
  (the `flags.txt` block is `build.sh:234-259`, with `walk_flags` at 250).
  This pin records `ReleaseFast`; `ReleaseSafe` is the diagnostic alternate.
- Matched lane root is `walk_matched.zig`, which imports `walk.zig` at
  `walk_matched.zig:8` (`const walk = @import("walk.zig");`), so the
  differential compiles this pinned body rather than a copy.
- Matched staging defines (`build.sh:55-64`): `-DFLAT_INLINE_S1=1`
  `-DFLAT_ESCLIST_GATE=1` `-DFLAT_ASCII_UTF8_SKIP=1` `-DFLAT_EMIT_AUTO=1`
  `-DFLAT_EMPTY_WALK=1`, with walk names `-DFLAT_WALK_NOPOL=leanllvm_json_zig_walk_val_nopol`
  `-DFLAT_WALK_POL=leanllvm_json_zig_walk_val_pol`
  `-DFLAT_WALK_EMPTY=leanllvm_json_zig_walk_empty`.
- C objects (`build.sh:145-146`): `-O3 -march=x86-64-v3 -mpclmul -std=gnu11
  -falign-loops=64 -falign-functions=64 -I kernel/json`.
- Adapter (`build.sh:192-194`): `-O2 -march=x86-64-v3 -mpclmul -std=gnu11
  $(leanc --print-cflags) -I kernel/json -DTAPE_ABI_ZIG=1`.
- Undefined-symbol gate: `build.sh:199-208`.
- Archive composition: `build.sh:218-227` (baseline archive, `ar d
  tape_abi.o`, `ar rcs tape_abi_zig.o tape_flat_zig.o c_helpers.o
  walk_<arm>.o`). Differential link: `build.sh:270-277` (`clang -O2 -march=x86-64-v3
  -mpclmul -std=gnu11 -I kernel/json`, then `diff_driver.o walk_<arm>.o
  c_helpers.o tape_flat_zig.o libnative_tape_baseline.a`).

## Harness

Files: `harness/generate.sh`, `harness/main.zig`, `harness/.gitignore`
(ignores `generated/` and `out/`).

How the pinned body is included: `generate.sh` reads
`$LEAN_LLVM_SRC/kernel/json/zig/walk.zig` in place, requires the checkout HEAD
to be the pinned commit, checks every `SHA256SUMS` entry with
`sha256sum --check --strict`, extracts lines 425-428 with `sed`, requires
exactly four lines whose first is the exact declaration and whose last is `}`,
and requires the extracted sha256 to equal `PUSHREC_SHA256`. It then writes
`harness/generated/pushrec_body.zig` as:

- one provenance comment line,
- the four extracted lines, byte for byte,
- one comment and a `pub fn harnessPushRec(...)` accessor that calls
  `pushRec(rec, count, tag, start, stop)`.

`main.zig` imports `generated/pushrec_body.zig` and calls `harnessPushRec`.
The generated directory is gitignored, so no committed file is used as the
harness build source; the four lines quoted earlier in this record are
documentation, not the build input. The harness cannot be built without the
pinned checkout and its checksum match.

Initial allocations and scalars per case:

- `tape: [8]u64`, filled with canary `0xDEADBEEFCAFEF00D`; the first `count0`
  words are initialized to `0x0123456789ABCDEF +% i`, the rest stay canary.
- Count cell inside `Frame { before: [2]u64, count: u64, after: [2]u64 }`,
  with `before = { 0xAAAAAAAAAAAAAAAA, 0xBBBBBBBBBBBBBBBB }` and
  `after = { 0xCCCCCCCCCCCCCCCC, 0xDDDDDDDDDDDDDDDD }`.
- The slot is `tape[count0]`; the observed count is `frame.count`.

Cases (7):

| case | site | tag | start | stop | count0 |
| --- | --- | --- | --- | --- | --- |
| open-object | walk.zig:453 | 2 | 10 | 11 | 2 |
| close-object-empty | walk.zig:511 | 3 | 40 | 41 | 2 |
| colon | walk.zig:538 | 5 | 60 | 61 | 2 |
| close-object-after-value | walk.zig:553 | 3 | 70 | 71 | 2 |
| comma | walk.zig:559 | 4 | 55 | 56 | 2 |
| empty-prefix | synthetic empty prefix | 2 | 1 | 2 | 0 |
| max-fields | synthetic field boundary | 10 | 0x3FFFFFFF | 0x3FFFFFFF | 1 |

Each positive case checks: the call returns normally (execution continues), the
count is `count0 + 1`, every prefix word is unchanged, the slot word equals the
expected word computed by a separate `recordWord` reimplementation of the
documented encoding (so the check binds the slot to that encoding rather than
to an independent oracle), and the frame guard words and every canary word
outside the slot are unchanged. The guard words are checked in the fixed order
0 `before[0]`, 1 `before[1]`, 2 `after[0]`, 3 `after[1]`.

Mismatch controls, run in the same process:

- Control 1 (changed expected word): the expected slot word is computed with
  `+% 1`; the run must report `kind=slot` for the first differing word and
  print its index, observed and expected words.
- Control 2 (changed frame byte): after the call and before any comparison,
  byte bit `0x100` of `frame.after[0]` is flipped; the run must report
  `kind=frame` at guard index 2 with observed and expected words.
- Control 3 (changed tape word outside the slot): after the call and before
  any comparison, byte bit `0x100` of `tape[count0 + 1]` is flipped; the run
  must report `kind=canary` at `count0 + 1` with observed and expected words.

Observed output (from `verify.sh`, release build, pinned Zig):

```
control word: caught open-object (kernel/json/zig/walk.zig:453): kind=slot index=2 observed=0x2c000000a2 expected=0x2c000000a3
control frame: caught comma (kernel/json/zig/walk.zig:559): kind=frame index=2 observed=0xcccccccccccccdcc expected=0xcccccccccccccccc
control canary: caught comma (kernel/json/zig/walk.zig:559): kind=canary index=3 observed=0xdeadbeefcafef10d expected=0xdeadbeefcafef00d
OK 7 cases, 3 controls
```

On any failed positive check or control the harness prints the failing case and
exits 1.

## Differential rebuild (recipe, not run)

The upstream differential was not run for this item, and no differential result
is claimed. The recipe is recorded so a later item can execute it against this
same pinned body.

Prerequisites, none of which this item provided: the pinned checkout's `.lake`
build directory with `libnative_tape_baseline.a` from
`probes/bench/native-tape.sh --lib-only` at the same `FLAT_VALIDATE`, the Lean
toolchain for `leanc`, and `clang`. From the pinned checkout root:

```bash
bash kernel/json/zig/build.sh --matched --adapter --fast
```

That driver compiles `walk_matched.zig` (which imports `walk.zig`, hence the
pinned `pushRec`), stages the matched defines, links `diff_driver` per
`build.sh:270-277`, and runs it over `tests/json/corpus` per `build.sh:264-282`.
The adapter build compiles the Lean executable against both archives and
compares their suite output. These steps and their inputs are described here
only; they were not executed.

## Reproduction

The one supported command, run from this repository root:

```bash
bash source-verification/verify.sh
```

It checks the Zig version, then `generate.sh` (HEAD, all 14 hashes, pushRec
line count, first/last line and body sha256), builds the harness with the
recorded flags, runs it, requires the four output lines above, and checks
that this file names the commit, carries every hash, is ASCII-only and states
the no-claim limit. Observed: exit 0 and final line
`verify: pin reproduced at 89250da2e85080b0c4aaa4a8da87fc96863eea6c`.

The individual checks, all run and passing:

```bash
root=$(pwd)    # this repository root
cd /tmp/llvm-json
git rev-parse HEAD
sha256sum -c --strict "$root/source-verification/SHA256SUMS"
sed -n '425,428p' kernel/json/zig/walk.zig | sha256sum
grep -n 'pushRec(' kernel/json/zig/walk.zig
```

## Limits

No proof and no differential run is claimed here.

The harness executes the pinned writer body on seven fixed cases and
checks its word, count and guard effects. It is not a proof, it does not cover
the surrounding walk, tape capacity, or string/number payload handling, and it
makes no performance claim. Only the 14 files listed above are pinned; other
files in the checkout are not. Reproduction needs the external checkout at the
pinned commit and Zig 0.17.1, or the `LEAN_LLVM_SRC` and `ZIG` overrides.
