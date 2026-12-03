# Differential suite: pinned `pushRec`, Zigolean vs stock Zig

This directory is the behavior evidence tying the Zigolean model's execution of
the pinned `pushRec` body to the stock Zig compiler's execution of the same
four bytes. It is sampled evidence on the inputs in `cases.tsv`; it is not a
theorem of universal agreement and it does not replace the kernel proofs in
`Zigolean/Writer/`.

## What runs

- `zig/build.sh` checks the pinned Lean-LLVM checkout against
  `source-verification/SHA256SUMS`, extracts
  `kernel/json/zig/walk.zig` lines `PUSHREC_START`..`PUSHREC_END` with `sed`,
  requires the four-line shape and the `PUSHREC_SHA256` hash, and writes
  `zig/generated/pushrec_body.txt` (the four lines verbatim) and
  `zig/generated/pushrec_body.zig` (the same lines plus one accessor that calls
  `pushRec`). It then builds `zig/harness.zig` with
  `-target x86_64-linux-gnu -mcpu=x86_64_v3+pclmul -O ReleaseFast -fPIC
  -fcompiler-rt`.
- `lean/DiffMain.lean` requires `pushRecSrc` to equal
  `zig/generated/pushrec_body.txt`, then runs the recorded entry body of
  `pushRecModule` on the surface machine at `pushRecEnv`'s five bindings.
- `zig/harness.zig` reads `cases.tsv` at run time, builds the same tape and
  frame, and calls the extracted `pushRec`.
- `lean/Compare.lean` reads the table and the two observation streams, checks
  the expectations below with its own `recordWord`, and prints `ok <case>` per
  case, or the first `mismatch` line.

## Prerequisites

- Lean 4.35.0 and Zig 0.17.1, normally through the repository's dev shell.
- The pinned Lean-LLVM checkout at the path `source-verification/pin.env`
  records in `LEAN_LLVM_SRC_DEFAULT` (or the path in `LEAN_LLVM_SRC`), whose
  files match `source-verification/SHA256SUMS`. The remote copy has no `.git`;
  the content hashes bind the source.

## Commands (from the repository root)

```bash
bash differential/run.sh                            # build, run, compare, metadata
bash differential/verify.sh                         # recorded hashes + controls
bash differential/compare.sh --control-word comma   # expect exit 1
bash differential/compare.sh --control-frame comma  # expect exit 1
```

`run.sh` never writes `expected/`. The recorded `expected/` files are captured
from an observed green run: `metadata.txt`, `observations.sha256` for
`lean.obs` and `zig.obs`, and `sources.sha256` for the tracked sources.

## Case table (`cases.tsv`)

Header `# name`, then the column header, then tab-separated
`name tag start stop count0 capacity prefix kind reason`.

`prefix` is `-` or comma-separated `0x` plus 16 lowercase hex digits; `kind` is
`defined` or `excluded`; `reason` is `-`, `room`, `field-bound`, or `span`.
Every row has `capacity = 8`; another capacity is a configuration error in
both runners, and so is a declared kind or reason that the domain below
contradicts. For a `defined` row the prefix must carry exactly `count0` words
and the reason must be `-`; an `excluded` row is refused before any heap is
built — its prefix field is parsed but never placed on the tape.

Both runners check the writer contract's domain before any heap is built, with
this precedence:

```text
count0 >= capacity                              -> excluded "room"
tag >= 16 or start >= 2^30 or stop >= 2^30      -> excluded "field-bound"
not (start < stop)                              -> excluded "span"
otherwise                                       -> defined
```

The two excluded rows are that domain's negation: `count0 = capacity` (the
room bound) and `start = 2^30` (the field bound). They are refused and never
executed.

## Observation grammar

One line per case, in table order, LF-terminated:

```text
defined  := "case" TAB name TAB "defined" TAB "outcome=" outcome TAB
            "count=" decimal TAB "words=" hexlist TAB "frame=" framelist
excluded := "case" TAB name TAB "excluded" TAB reason
hex      := "0x" 16 lowercase hex digits
hexlist  := hex ("," hex)*            -- exactly 8 entries
framelist:= hex "," hex "," hex "," hex
```

A defined case is a normal void return, so its outcome is `halted`; `count` is
the count cell after the call. `recordWord tag start stop` is
`tag ||| (start <<< 4) ||| (stop <<< 34)`, written independently of the
library's `packedWord`.

## Tape and frame

Both sides use one tape allocation and one count-frame allocation, word for
word: 8 tape words (64 bytes), the prefix in words `0..count0-1`, the canary
`0xdeadbeefcafef00d` elsewhere (word `count0` is the written slot); a 40-byte
frame of `0xaaaaaaaaaaaaaaaa`, `0xbbbbbbbbbbbbbbbb`, the count value,
`0xcccccccccccccccc`, `0xdddddddddddddddd`, with the count pointer at offset
16. The reported frame is the four guard words in that order, omitting the
count word itself.

## Controls

`Compare.lean` selects its controls by environment variable, which
`compare.sh` maps from its flags:

- `--control-word <case>` (`DIFF_CONTROL_WORD`): the expected slot word for
  that case is `recordWord tag start stop + 1`, so the observed native word
  differs from the expectation.
- `--control-frame <case>` (`DIFF_CONTROL_FRAME`): the parsed stock-Zig
  `after[0]` guard word is xored with `0x100` before the checks.

Both controls are expected to exit 1; `verify.sh` requires that and the
`kind=slot` / `kind=frame` diagnostics on `case=comma index=2`.

## Limits

The suite covers nine defined inputs and two excluded ones, one compiler, one
target, and one optimization mode, all recorded in `expected/metadata.txt`. It
does not exercise the callers' `pu < n` input-length invariant (the caller
theorems carry it) and it claims no universal agreement.
