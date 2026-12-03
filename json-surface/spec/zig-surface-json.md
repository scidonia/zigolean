# Zig surface fragment required by the JSON kernel

This document pins the Zig surface a JSON kernel actually uses, as a lexical
census of the kernel sources rather than a grammar of Zig. It records the exact
inputs, the scan that produces the census, the counted constructs and their
first occurrence, the denotation each counted form is given, and the boundary of
the counted row set. A construct absent from the census is outside the first
denotation scope: it is added only by adding a scan row and recording the
decision, never by widening the fragment speculatively.

## Pinned inputs

- Lean-LLVM revision: `beb66c7ed5d7a5254e42573ef23a3dff3fef350b`
- Kernel path: `kernel/json/zig/`

| File | Lines | SHA-256 |
| --- | ---: | --- |
| `walk.zig` | 815 | `7dd566c280a58ea7a8c3f677353ddd9a1ee5a82b494ccd7edc5b61800baa4c1b` |
| `walk_matched.zig` | 29 | `0f1b2283ea244415e471ab2ffc5814ac01845df243f3e2b9636c1439290b44b5` |
| `walk_parity.zig` | 15 | `e5d6bb3ead763b88095334595d1a1524b5da59d2f4572b1cc2fc12d3658316cd` |

## Reproduce

Extract the pinned kernel into a work directory, enter it, and run the scan from
this checkout. The scan takes exactly one directory argument and discovers the
`.zig` files underneath it.

```bash
mkdir -p <work-dir>
git -C <lean-llvm-checkout> archive beb66c7ed5d7a5254e42573ef23a3dff3fef350b kernel/json/zig \
  | tar -x -C <work-dir>
cd <work-dir>
bash <zigolean-checkout>/json-surface/scan.sh kernel/json/zig
```

The observed stdout is byte-for-byte:

```text
## files
kernel/json/zig/walk.zig
kernel/json/zig/walk_matched.zig
kernel/json/zig/walk_parity.zig

## constructs
fn                23  kernel/json/zig/walk.zig:108
pub                4  kernel/json/zig/walk.zig:177
const            138  kernel/json/zig/walk.zig:43
var               45  kernel/json/zig/walk.zig:208
struct             6  kernel/json/zig/walk.zig:88
enum               0  -
union              0  -
extern             7  kernel/json/zig/walk.zig:88
export             0  -
callconv           2  kernel/json/zig/walk.zig:792
comptime          25  kernel/json/zig/walk.zig:101
inline             7  kernel/json/zig/walk.zig:207
noalias            0  -
if                90  kernel/json/zig/walk.zig:102
else              16  kernel/json/zig/walk.zig:218
while             10  kernel/json/zig/walk.zig:231
for                0  -
break              0  -
continue           0  -
return            66  kernel/json/zig/walk.zig:186
try                0  -
switch             0  -
catch              0  -
orelse             0  -
defer              0  -
errdefer           0  -
and               27  kernel/json/zig/walk.zig:210
or                11  kernel/json/zig/walk.zig:105
@export            5  kernel/json/zig/walk_matched.zig:26
@import            2  kernel/json/zig/walk_matched.zig:8
@intCast          58  kernel/json/zig/walk.zig:152
@truncate          1  kernel/json/zig/walk.zig:276
@bitCast           2  kernel/json/zig/walk.zig:215
@ptrCast           2  kernel/json/zig/walk.zig:214
@alignCast         0  -
@sizeOf            4  kernel/json/zig/walk.zig:102
@offsetOf          1  kernel/json/zig/walk.zig:104
@as               50  kernel/json/zig/walk.zig:213
@splat             2  kernel/json/zig/walk.zig:215
@Vector            4  kernel/json/zig/walk.zig:214
@ctz               1  kernel/json/zig/walk.zig:218
@compileError      5  kernel/json/zig/walk.zig:102
[*]               46  kernel/json/zig/walk.zig:109
*const             3  kernel/json/zig/walk.zig:716
*align             2  kernel/json/zig/walk.zig:214
?*                 0  -
?[                 0  -
```

The scan exits `0` with empty stderr on this input. A zero-count row prints `-`
as its anchor, never an empty field.

## Constructs present

The 31 rows whose count is nonzero in the pinned kernel. Counts and anchors are
copied from the run above.

| Token | Count | First anchor | Rule |
| --- | ---: | --- | --- |
| `fn` | 23 | `kernel/json/zig/walk.zig:108` | R1 |
| `pub` | 4 | `kernel/json/zig/walk.zig:177` | R2 |
| `const` | 138 | `kernel/json/zig/walk.zig:43` | R3 |
| `var` | 45 | `kernel/json/zig/walk.zig:208` | R3 |
| `struct` | 6 | `kernel/json/zig/walk.zig:88` | R4 |
| `extern` | 7 | `kernel/json/zig/walk.zig:88` | R5 |
| `callconv` | 2 | `kernel/json/zig/walk.zig:792` | R5 |
| `comptime` | 25 | `kernel/json/zig/walk.zig:101` | R6 |
| `inline` | 7 | `kernel/json/zig/walk.zig:207` | R6 |
| `if` | 90 | `kernel/json/zig/walk.zig:102` | R7 |
| `else` | 16 | `kernel/json/zig/walk.zig:218` | R7 |
| `while` | 10 | `kernel/json/zig/walk.zig:231` | R7 |
| `return` | 66 | `kernel/json/zig/walk.zig:186` | R8 |
| `and` | 27 | `kernel/json/zig/walk.zig:210` | R9 |
| `or` | 11 | `kernel/json/zig/walk.zig:105` | R9 |
| `@export` | 5 | `kernel/json/zig/walk_matched.zig:26` | R15 |
| `@import` | 2 | `kernel/json/zig/walk_matched.zig:8` | R14 |
| `@intCast` | 58 | `kernel/json/zig/walk.zig:152` | R10 |
| `@truncate` | 1 | `kernel/json/zig/walk.zig:276` | R10 |
| `@bitCast` | 2 | `kernel/json/zig/walk.zig:215` | R11 |
| `@ptrCast` | 2 | `kernel/json/zig/walk.zig:214` | R11 |
| `@sizeOf` | 4 | `kernel/json/zig/walk.zig:102` | R13 |
| `@offsetOf` | 1 | `kernel/json/zig/walk.zig:104` | R13 |
| `@as` | 50 | `kernel/json/zig/walk.zig:213` | R10 |
| `@splat` | 2 | `kernel/json/zig/walk.zig:215` | R12 |
| `@Vector` | 4 | `kernel/json/zig/walk.zig:214` | R12 |
| `@ctz` | 1 | `kernel/json/zig/walk.zig:218` | R12 |
| `@compileError` | 5 | `kernel/json/zig/walk.zig:102` | R13 |
| `[*]` | 46 | `kernel/json/zig/walk.zig:109` | R11 |
| `*const` | 3 | `kernel/json/zig/walk.zig:716` | R11 |
| `*align` | 2 | `kernel/json/zig/walk.zig:214` | R11 |

## Constructs absent

The 16 rows whose count is zero in the pinned kernel. Each is absent from the
pinned kernel, out of the first denotation scope, rejected with a span rather
than mis-parsed, and added only with a new scan row and a recorded decision.

| Token | Count | First anchor | Disposition |
| --- | ---: | --- | --- |
| `enum` | 0 | `-` | absent from the pinned kernel; out of scope; reject with a span; add only with a new scan row and a recorded decision |
| `union` | 0 | `-` | absent from the pinned kernel; out of scope; reject with a span; add only with a new scan row and a recorded decision |
| `export` | 0 | `-` | absent from the pinned kernel; out of scope; reject with a span; add only with a new scan row and a recorded decision |
| `noalias` | 0 | `-` | absent from the pinned kernel; out of scope; reject with a span; add only with a new scan row and a recorded decision |
| `for` | 0 | `-` | absent from the pinned kernel; out of scope; reject with a span; add only with a new scan row and a recorded decision |
| `break` | 0 | `-` | absent from the pinned kernel; out of scope; reject with a span; add only with a new scan row and a recorded decision |
| `continue` | 0 | `-` | absent from the pinned kernel; out of scope; reject with a span; add only with a new scan row and a recorded decision |
| `try` | 0 | `-` | absent from the pinned kernel; out of scope; reject with a span; add only with a new scan row and a recorded decision |
| `switch` | 0 | `-` | absent from the pinned kernel; out of scope; reject with a span; add only with a new scan row and a recorded decision |
| `catch` | 0 | `-` | absent from the pinned kernel; out of scope; reject with a span; add only with a new scan row and a recorded decision |
| `orelse` | 0 | `-` | absent from the pinned kernel; out of scope; reject with a span; add only with a new scan row and a recorded decision |
| `defer` | 0 | `-` | absent from the pinned kernel; out of scope; reject with a span; add only with a new scan row and a recorded decision |
| `errdefer` | 0 | `-` | absent from the pinned kernel; out of scope; reject with a span; add only with a new scan row and a recorded decision |
| `@alignCast` | 0 | `-` | absent from the pinned kernel; out of scope; reject with a span; add only with a new scan row and a recorded decision |
| `?*` | 0 | `-` | absent from the pinned kernel; out of scope; reject with a span; add only with a new scan row and a recorded decision |
| `?[` | 0 | `-` | absent from the pinned kernel; out of scope; reject with a span; add only with a new scan row and a recorded decision |

## Denotation rules

Each included token is given exactly one rule here. The census counts textual
occurrences while these rules classify syntactic forms, so one token may name
several forms (`extern fn` and `extern struct`) and a row is not a one-to-one
mapping to a rule.

**R1 — `fn`.** A function item and its body: parameters bind into the core store
at entry and the body is a core command sequence whose normal completion is the
procedure term. The same form declares a parameterised container when its result
is a `type`, as in `fn Instance(comptime cfg: Config) type { ... }` at
`walk.zig:773`: the container body is specialised before denotation, so it is
denotated per instantiating configuration. `type` is a primitive type name here,
not a rejected form.

**R2 — `pub`.** A visibility modifier. It changes no runtime state and has no
core command; it appears only so the census records that the kernel declares
exported API.

**R3 — `const`, `var`.** `var` introduces a mutable local binding over the core
store; `const` introduces a binding fixed at its declaration. At file scope a
`const` is an elaboration-time definition (a named value, or a type definition
such as `const Writer = struct { ... }`), not a core-store local. The same token
also spells pointer constness (`*const`, `[*]const`), which the census counts
and R11 classifies.

**R4 — `struct`.** A record type with fixed field order and value semantics.

**R5 — `extern`, `callconv`.** `extern fn` declares an opaque typed call whose
callee body is not modelled; `extern struct` declares a record type with
C-compatible layout whose size and field offsets are load-bearing (the kernel
checks them with `@sizeOf`/`@offsetOf`), so that layout is part of the boundary
assumption; `callconv(.c)` marks a defined function whose body is denotated
normally, with only the C ABI at its exported boundary unproved.

**R6 — `comptime`, `inline`.** A `comptime` parameter or expression is resolved
during elaboration and contributes no runtime command of its own; `inline fn`
declares a function whose calls are forced inline, so its body is denotated
normally at each call site and only the inlining obligation is an implementation
property. `comptime` is elaboration-time while `inline fn` is runtime code with
an inlining guarantee. The parameterised-container
`fn ... (comptime ...) type { ... }` form belongs to R1.

**R7 — `if`, `else`, `while`.** Core command sequencing and loop rules; a loop
body carries its own local state across iterations.

**R8 — `return`.** Procedure exit carrying the returned value.

**R9 — `and`, `or`.** Short-circuit boolean connectives.

**R10 — `@as`, `@intCast`, `@truncate`.** Coercion with explicit width, narrowing
for `@intCast`, and low-bit truncation for `@truncate`. `@intCast` is checked
narrowing that traps on loss in safe build modes and is unchecked in
release-fast modes, where loss is undefined behaviour; it is therefore not
always checked, and the census does not assume a build mode.

**R11 — `@bitCast`, `@ptrCast`, `[*]`, `*const`, `*align`.** Bit
reinterpretation at equal width, pointer reinterpretation, the many-item pointer
form, pointer constness, and an alignment specification. Widths and layout are
drawn from the pinned target.

**R12 — `@Vector`, `@splat`, `@ctz`.** Fixed-lane SIMD vectors, a lane broadcast,
and count-trailing-zeros over a fixed-width word; `@ctz(0)` is undefined.

**R13 — `@sizeOf`, `@offsetOf`, `@compileError`.** Target layout constants and an
elaboration abort. Layout values are target-dependent; the values the kernel
observes are not proved here.

**R14 — `@import`.** A module reference resolved at elaboration; it contributes
no runtime command.

**R15 — `@export`.** A symbol exposed at the ABI boundary. The boundary is not
proved; the census records only that the kernel declares the export.

## Row-set boundary

The counted set is the declaration and control keywords the kernel uses, the
builtins it calls, and five pointer/slice forms. Identifiers, primitive type
names (including `type` and the integer, boolean, and C integer spellings), and
literals and operators are not rows. `type` appears in this boundary only as a
primitive type name, not as a rejected form. Standalone `align` is not a row
either: the kernel's two `align` occurrences are the `*align(1)` qualifiers
already counted by the `*align` row. Absence from the row set is not a claim
about the kernel; it only means the census does not count that form.

## Limits

This is a lexical census stripped of comments and literal contents, not a Zig
parser and not a semantic analysis. First anchors are first occurrences, not all
sites. Counts overlap by design: `const` includes pointer constness, and `[*]`
composes forms such as `[*]const`, `[*]u64`, and `[*]u8`. The `extern` boundary is
not proved. The result is pinned to the tree above and says nothing about other
revisions. Enumeration requires every directory under the scanned root to be
readable; an enumeration failure exits `2` rather than reporting a partial
census. The multiline-string rule is defined and implemented but no such line
occurs in this kernel, so it is unexercised by this run.
