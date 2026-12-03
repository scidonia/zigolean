# Zig surface fragment required by the JSON kernel

Extracted mechanically by `json-surface/scan.sh`, run from a checkout of
Lean-LLVM at `beb66c7`:

```
bash json-surface/scan.sh kernel/json/zig
```

The scan is the authority for this list. A construct absent from the scan is out of
the first denotation scope; it is added only with a new scan row and a recorded
decision, not by widening the grammar first.

## files
kernel/json/zig/walk.zig
kernel/json/zig/walk_matched.zig
kernel/json/zig/walk_parity.zig

## constructs
fn            23  kernel/json/zig/walk.zig:108
const        134  kernel/json/zig/walk.zig:43
var           45  kernel/json/zig/walk.zig:208
struct         8  kernel/json/zig/walk.zig:14
enum           1  kernel/json/zig/walk.zig:94
union          0  
extern         7  kernel/json/zig/walk.zig:88
export         8  kernel/json/zig/walk.zig:8
@export        5  kernel/json/zig/walk_matched.zig:26
@import        2  kernel/json/zig/walk_matched.zig:8
@intCast      48  kernel/json/zig/walk.zig:152
@truncate      1  kernel/json/zig/walk.zig:276
@bitCast       2  kernel/json/zig/walk.zig:215
@ptrCast       2  kernel/json/zig/walk.zig:214
@alignCast     0  
@sizeOf        3  kernel/json/zig/walk.zig:102
@offsetOf      1  kernel/json/zig/walk.zig:104
@as           45  kernel/json/zig/walk.zig:213
@splat         2  kernel/json/zig/walk.zig:215
@Vector        3  kernel/json/zig/walk.zig:214
@ctz           1  kernel/json/zig/walk.zig:218
comptime      20  kernel/json/zig/walk.zig:101
inline         7  kernel/json/zig/walk.zig:207
callconv       2  kernel/json/zig/walk.zig:792
noalias        0  
if            90  kernel/json/zig/walk.zig:102
else          17  kernel/json/zig/walk.zig:205
while         10  kernel/json/zig/walk.zig:231
for            3  kernel/json/zig/walk.zig:21
break          0  
continue       0  
return        66  kernel/json/zig/walk.zig:186
try            3  kernel/json/zig/walk.zig:335
switch         0  
catch          0  
orelse         0  
defer          0  
errdefer       0  
?*             0  
?[             0  

## Included forms and their denotation rule

| Form (as scanned) | Denotation |
| --- | --- |
| `fn`, `return`, `try` | procedure entry/exit; `try` lowers to the core error propagation for the fragment's error unions |
| `const`, `var`, declarations | typed local bindings over the core store; initializer evaluated left to right |
| `struct`, `enum` declarations | record and enumeration types with fixed field order; value semantics |
| `extern`, `callconv`, `@export` | opaque typed calls, no body modelled; ABI at the boundary, not proved |
| integer literals and `@as`, `@intCast`, `@truncate` | arithmetic with explicit bit width and checked/truncating conversion per Zig's rule |
| `@bitCast`, `@ptrCast`, `@sizeOf`, `@offsetOf` | layout-dependent operations over the core heap model, width and offset drawn from the pinned target |
| slices, pointers, indexing | core slice descriptors and memory access, bounds checked as the core does |
| `if`, `else`, `while`, `for` | core command sequencing and loop rules; each loop carries the body's local state |
| `comptime`, `inline` | elaboration-time specialization; no runtime effect and no separate core command |
| `@splat`, `@Vector`, `@ctz` | vector construction and bit operations over fixed-width words |

## Out of scope (absent from the kernel scan)

`switch`, `catch`, `orelse`, `defer`, `errdefer`, `noalias`, `union`, optional pointers
(`?*`, `?[`) and error-union literals are not present in the scanned kernel, so they are
not in the first fragment. The parser must still reject them with a span rather than
mis-parse them.

## Limits

This is a surface model of one kernel, not of Zig. It says nothing about forms the scan
does not list, and it does not claim that the kernel's `extern` boundary is proved.
