# Comparison tests

The tests compare the Lean interpreter against stock Zig on the same admitted
programs and the same byte inputs.

A small program admitted by the surface syntax lives under
`tests/fixtures/compare`. Its stock-Zig twin lives under
`examples/zig/kernels` and differs only in the `pub` on the declaration line.
Two drivers run every program on four byte-input classes: the Lean driver
elaborates and interprets the fixture, and the stock-Zig driver calls the
kernel. Their result tables must agree row for row.

## Layout

| Path | Contents |
| --- | --- |
| `tests/fixtures/inputs.tsv` | four input classes, one row per class |
| `tests/fixtures/compare/*.zig` | the three admitted programs |
| `tests/fixtures/reject/*.zig` | programs the surface rejects |
| `tests/fixtures/reject/expected.tsv` | expected phase and tag per rejection |
| `tests/drivers/CompareMain.lean` | Lean driver: parse, elaborate, interpret |
| `examples/zig/driver.zig` | stock-Zig driver |
| `examples/zig/kernels/*.zig` | stock-Zig kernels |
| `tests/checks/z7-harness.sh` | the comparison harness |
| `tests/checks/z7-compare.sh` | the check of the command documented below |

Every comparison line has the shape

    <program>	<class>	ret=<value>	p<index>=<decimal bytes>

with one `p<index>` field per slice parameter, in signature order.

## Input classes

`tests/fixtures/inputs.tsv` is read by both drivers, so the bytes are shared
rather than duplicated:

| Class | Bytes |
| --- | --- |
| `empty` | no bytes |
| `all-zero` | `0,0,0,0,0,0,0,0` |
| `all-nonzero` | `255,255,255,255,255,255,255,255` |
| `mixed` | `0,255,0,7,255,0,1,0` |

Three programs times four classes gives twelve comparison rows.

The rejection directory holds five programs: three rejected by the parser
(`pub`, the `*` operator, a string literal) and two rejected during
elaboration (a write to an immutable binding, a store through a read-only
slice). `expected.tsv` records the phase and the closed tag for each.

## Running the comparison

From the repository root:

```bash
bash tests/checks/z7-compare.sh
```

The check runs `tests/checks/z7-harness.sh` once and prints its output: the
pinned compiler and target observations, both result tables, and the rejection
observations. It then prints one result line per assertion and exits nonzero
if any assertion fails.

The harness pins the compiler it compares against. It asserts that
`zig version` reports `0.17.1` and builds the stock driver with target
`x86_64-linux-gnu`. Both sides are built through `nix develop --offline`, and
the Lean driver is invoked through the same shell.

## Observed output

The command begins with the pins and the kernel-sync count:

```text
zig version: 0.17.1
zig target: x86_64-linux-gnu
kernel sync: 3 fixtures
```

The harness then passes through its `lake build` output, including replayed
modules and linter diagnostics; those lines are omitted here. The comparison
blocks follow.

```text
LEAN INTERPRETER
countNonzero	all-nonzero	ret=8	p0=255,255,255,255,255,255,255,255
countNonzero	all-zero	ret=0	p0=0,0,0,0,0,0,0,0
countNonzero	empty	ret=0	p0=
countNonzero	mixed	ret=4	p0=0,255,0,7,255,0,1,0
incrementBytes	all-nonzero	ret=8	p0=0,0,0,0,0,0,0,0
incrementBytes	all-zero	ret=8	p0=1,1,1,1,1,1,1,1
incrementBytes	empty	ret=0	p0=
incrementBytes	mixed	ret=8	p0=1,0,1,8,0,1,2,1
packNonzero	all-nonzero	ret=8	p0=255,255,255,255,255,255,255,255	p1=255,255,255,255,255,255,255,255
packNonzero	all-zero	ret=0	p0=0,0,0,0,0,0,0,0	p1=0,0,0,0,0,0,0,0
packNonzero	empty	ret=0	p0=	p1=
packNonzero	mixed	ret=4	p0=0,255,0,7,255,0,1,0	p1=255,7,255,1,255,0,1,0

STOCK ZIG
countNonzero	all-nonzero	ret=8	p0=255,255,255,255,255,255,255,255
countNonzero	all-zero	ret=0	p0=0,0,0,0,0,0,0,0
countNonzero	empty	ret=0	p0=
countNonzero	mixed	ret=4	p0=0,255,0,7,255,0,1,0
incrementBytes	all-nonzero	ret=8	p0=0,0,0,0,0,0,0,0
incrementBytes	all-zero	ret=8	p0=1,1,1,1,1,1,1,1
incrementBytes	empty	ret=0	p0=
incrementBytes	mixed	ret=8	p0=1,0,1,8,0,1,2,1
packNonzero	all-nonzero	ret=8	p0=255,255,255,255,255,255,255,255	p1=255,255,255,255,255,255,255,255
packNonzero	all-zero	ret=0	p0=0,0,0,0,0,0,0,0	p1=0,0,0,0,0,0,0,0
packNonzero	empty	ret=0	p0=	p1=
packNonzero	mixed	ret=4	p0=0,255,0,7,255,0,1,0	p1=255,7,255,1,255,0,1,0

REJECTIONS
reject	assign-const	elab	immutableWrite:x
reject	readonly-store	elab	readonlyStore
reject	unsupported-multiply	parse	unsupportedOperator:*
reject	unsupported-pub	parse	unsupportedKeyword:pub
reject	unsupported-string	parse	unsupportedLiteral:string

compare tables agree
rejection tags agree

fixture/class rows: 12
rejection cases: 5

harness-exit: ok
pins: ok
table-shape: ok
lean-rows: ok
stock-rows: ok
rejection-tags: ok
harness-verdict: ok
divergence-double: ok
divergence-difference: ok
tree-unchanged: ok
all 10 checks passed
```

## What the check asserts

The ten result lines above correspond to:

- the harness exits zero;
- the pinned version, target, and kernel-sync lines each appear exactly once;
- the three marker lines appear once each, with twelve Lean rows, twelve stock
  rows, and five rejection rows;
- the Lean table and the stock table each equal the twelve pinned rows byte
  for byte;
- the five rejection lines equal the pinned phase and tag table byte for byte;
- the harness's own verdict and count lines each appear exactly once;
- the sensitivity build below has the expected shape;
- its table differs from the Lean table in exactly the rows the changed
  constant drives;
- no file under `tests/` or `examples/zig/` changed during the check.

## Sensitivity control

Two identical tables only show agreement, not that the comparison can tell a
difference. The check therefore copies `examples/zig/driver.zig` and the
kernels to a temporary directory, changes the one wrapping addend in
`examples/zig/kernels/incrementBytes.zig` from `+% 1;` to `+% 2;`, and builds
that copy through the same route and target. It asserts that the copy differs
from the tracked kernel in that line only, and that the resulting table
differs from the Lean table in exactly the three non-empty `incrementBytes`
rows. The `empty` row is unchanged because the loop body never runs.

This is the check's only sensitivity control: it changes a kernel constant,
not the harness's mismatch path. The harness's own behavior when the tables
disagree is not exercised here.
