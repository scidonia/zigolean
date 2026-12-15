# Z0 — Formal Zig subset semantics for the Python fast path

**Status:** planner decision record, statements pinned and scoped; no `.lean`
file is written by this record. Base revision `69983d5`; worktree
`/home/gavin/.omp/wt/z0`.

**Workflow.** `skill://scidonia-lean-proof-review`, DAG item Z0 of
`docs/planning/end-to-end-proof-dag.md`. No `scidonia-plan-reviewer` and no
`scidonia-contract-runner` run in this workflow; the formalization contract of
`rule://scidonia-formal-verification` replaces the behavior-contract gate. No
front-loaded plan-review round is taken; the per-item drift check and the split
final review are the gates. The journal/request-artifact locator is owned by the
conducting session and is not available to this planner task; the `Source`
fields below therefore quote the original Z0 assignment text delivered in task
context rather than inventing an artifact path. Everything in
`Zigolean/Theory/ZigSubset/` is a new module; `Zigolean/Core`,
`Zigolean/Semantics/Exec`, `Zigolean/Surface`, the lakefile, and `python/` are
not edited.

**Decision.** Z0 adds a self-contained formal subset under
`Zigolean/Theory/ZigSubset/` covering exactly the Zig features the Python
fast-path inventory uses, reusing the existing heap/slice/pointer model rather
than duplicating it. The subset has a span-carrying syntax and static
well-formedness (`Syntax`), runtime values and mutable locals (`Values`), pointer
arithmetic and checked memory access over `Zigolean.Semantics.Model`
(`Memory`), a deterministic fuel-indexed operational semantics with an explicit
exit discipline, reverse-order `defer`/`errdefer`, `try`/`catch`/`orelse`, loops,
and recursion (`Semantics`), a source-program interface plus a *placeholder*
refinement relation for Z3/Z7 (`Contract`), a sanitized pure example with proved
basic properties (`Example`), and non-triviality witnesses plus axiom reports
(`Witness`). No theorem claims that the shipped parser or encoder refines any
model; Z3/Z7 supply the refinement proofs against `Contract.Refines`.

The subset models a partial lane-wise SIMD subset (vector types, comparisons and
bitwise ops, `@splat`, boolean-vector `@bitCast`, single-element pointer
dereference loads of `@Vector(N, u8)`, and unsigned-lane `@reduce(.Or, …)` via
`Builtin.reduceOr`), scalar unsigned nonzero `@ctz` (with `@ctz(0)` faulting
`.undefinedValue`), source `if` expressions (with lazy branch evaluation; the
source encoder lowers a `return` leaf in an if-expression initializer to a
mutable local plus a statement-level `return`), and scalar pointer addition over
unsigned integer pointees, and does **not** model indexed vector
pointer loads, vector stores or arithmetic, vector reductions other than
`@reduce(.Or, …)` on unsigned vectors, vector `@ctz`/`@clz`,
float arithmetic or formatting, arbitrary `std.*` library semantics, `@import`,
tagged unions, `@intFromPtr`,
`anytype`/`comptime` type-generic functions, variadic-call internals, or
threads/atomics. The complete list, with inventory anchors, is in
[Unsupported features](#unsupported-features).

**Revision record (planner, this pass).** This record was revised to the Z0
minimality requirement:

- **R1 — executable semantics only.** `EvalRel`/`ExecRel`, the
  soundness/determinism items (`Z0-E1`–`Z0-E4`), and `run_fuel_monotone`
  (`Z0-E5`) are removed. The fuel-indexed `eval`/`exec`/`call` *is* the
  operational semantics; determinism is by construction.
- **R2 — generic element identity.** `Val.slice`, `Val.manyPtr`, and
  `Val.singlePtr` carry the element `Ty` alongside the byte-oriented
  `SliceDesc`/`PtrDesc`. `Core.Ty` in the descriptor cannot express `strct` or
  `opaque`, while the fast path uses `*Dom`, `*Scratch`, `[]Node`, and
  `[]?*PyObject`. `Memory.lean` helpers take the element `Ty` with the
  descriptor.
- **R3 — layout table, not a fabricated C layout.** `Ty.sizeOf`/`Ty.offsetOf`
  are replaced by partial `Ty.byteSize?`/`Ty.alignOf?` (`none` for aggregates
  and `opaque`), and `Program.layout : LayoutTable` supplies aggregate ABI
  facts. `@sizeOf`/`@offsetOf` on aggregates are layout-table assertions.
- **R4 — trimmed memory lemmas.** `Z0-M1`, `Z0-M4`, and `Z0-M5` are dropped;
  `Z0-M2` and `Z0-M3` remain as one-line unfoldings of the model's own
  definitions.

This revision is the planner's response to the Z0 minimality requirement and is
not a weakening of the semantics: every feature listed in §1 still has a
transition rule; only redundant specification/relation layers and lemmas that
restate the model's own definitions are removed.

---

## 1. Counted inventory of the fast path

Nine files, `python/src/*.zig`, 9,809 lines. Census run from
`/home/gavin/.omp/wt/z0/python/src` with `rg 15.1.0`; every row is
`rg -o -e '<regex>'` occurrences. Columns are, in order,
`dom / dumps / fused_ext / json_ext / sink / tiny_ext / walk / walk_matched / dict_ext`.
The authoritative command shape and the per-file vectors are:

```bash
cd /home/gavin/.omp/wt/z0/python/src
for f in zigolean_dom.zig zigolean_dumps.zig zigolean_fused_ext.zig \
         zigolean_json_ext.zig zigolean_sink.zig zigolean_tiny_ext.zig \
         zigolean_walk.zig zigolean_walk_matched.zig zigolean_dict_ext.zig; do
  printf '%s ' "$f"; rg -o -e '<ROW REGEX>' -- "$f" | wc -l
done
```

| Feature | Regex | total | per-file vector | scope decision |
|---|---|---:|---|---|
| error-set declaration | `error\{` | 5 | 1/1/1/1/0/1/0/0/0 | modelled: finite `ErrorSet`, `\|\|` union |
| error-union return (Zig form) | `\)\s*[A-Za-z_?*\[\]0-9 .]*!` | 281 | 73/44/31/94/15/10/12/0/2 | modelled: `errorUnion` |
| optional types (upper bound) | `\?\*?[A-Za-z_\[]` | 366 (290 lines) | 59/7/8/220/7/5/0/0/60 | modelled: `optional` |
| `try` | `\btry\b` | 249 | 50/52/37/91/1/18/0/0/0 | modelled |
| `catch` | `\bcatch\b` | 53 | 5/10/4/22/11/1/0/0/0 | modelled, incl. payload binding |
| `orelse` | `\borelse\b` | 135 | 31/5/2/93/2/1/0/0/1 | modelled |
| `defer` | `\bdefer\b` | 46 | 5/0/2/37/2/0/0/0/0 | modelled |
| `errdefer` | `\berrdefer\b` | 12 | 8/0/1/1/0/2/0/0/0 | modelled, error exits only |
| `switch` | `\bswitch\b` | 45 | 14/0/9/18/1/3/0/0/0 | modelled, statement + expression |
| `comptime` | `\bcomptime\b` | 84 | 4/10/4/21/20/1/23/1/0 | modelled: params/blocks, layout asserts |
| `extern fn` declaration | `^\s*extern fn` | 105 | 18/2/5/53/10/0/5/0/12 | modelled as `ExternDecl` + oracle |
| `enum` declaration | `\benum\s*[({]` | 7 | 2/1/0/4/0/0/0/0/0 | modelled with backing integer |
| `struct` declaration | `\bstruct\s*\{` | 75 | 17/6/5/30/6/1/6/0/4 | modelled, extern and plain |
| many-pointer `[*]T` | `\[\*` | 280 (267 lines) | 48/22/14/106/32/2/46/0/10 | modelled: `manyPtr` |
| single-pointer (upper bound) | `\*(const \|align\([0-9]+\) )?[A-Za-z_@\[]` | 798 (653 lines) | 143/91/41/369/35/20/46/0/53 | modelled: `ptr`, `sentinelPtr` |
| `@intCast` | `@intCast` | 415 | 37/31/106/73/73/37/58/0/0 | modelled: checked cast |
| `@truncate` | `@truncate` | 5 | 0/2/0/0/2/0/1/0/0 | modelled: wrapping cast |
| `@bitCast` | `@bitCast` | 23 | 5/11/1/1/3/0/2/0/0 | scalar and boolean-vector to same-width unsigned integer; other vector use unsupported |
| `@ptrCast` | `@ptrCast` | 162 | 15/22/9/106/6/0/2/0/2 | modelled |
| `@alignCast` | `@alignCast` | 33 | 7/0/1/25/0/0/0/0/0 | modelled as identity; alignment static only |
| `@constCast` | `@constCast` | 11 | 9/0/0/2/0/0/0/0/0 | modelled |
| `@as` | `@as` | 288 | 21/63/36/62/52/4/50/0/0 | modelled: ascription |
| `@sizeOf` | `@sizeOf` | 48 | 10/0/1/27/6/0/4/0/0 | modelled: layout function |
| `@offsetOf` | `@offsetOf` | 11 | 0/0/0/9/1/0/1/0/0 | modelled: layout function |
| `@compileError` | `@compileError` | 35 | 3/0/0/21/6/0/5/0/0 | modelled: static assertion failure |
| `while` | `\bwhile\s*\(` | 137 | 32/20/25/25/14/10/10/0/1 | modelled, continue expr |
| `for` | `\bfor\s*\(` | 16 (14 non-inline) | 1/3/3/8/0/1/0/0/0 | modelled over slices/arrays |
| `inline for` | `\binline for\s*\(` | 2 | 0/0/2/0/0/0/0/0/0 | modelled: comptime unroll |
| `break` | `\bbreak\b` | 24 | 3/2/12/3/0/4/0/0/0 | modelled |
| `continue` | `\bcontinue\b` | 25 | 2/4/6/12/0/1/0/0/0 | modelled |
| `fn` declaration | `^\s*(pub \|noinline \|inline \|export \|extern )*fn ` | 465 | 114/81/35/152/31/13/23/0/16 | modelled, first-order |
| tagged union `union(` | `union\(` | 0 | 0/0/0/0/0/0/0/0/0 | **absent** — named unsupported, see §2 |
| `callconv` | `callconv` | 18 | 0/0/1/12/0/1/2/0/2 | declaration flag only |
| `@export` | `@export` | 5 | 0/0/1/0/0/1/0/3/0 | not modelled (entry wiring) |

Census caveats carried forward: the optional-type and single-pointer rows are
upper bounds (the regex reaches string literals and the `*` operator); the
`for` row double-counts the two `inline for` occurrences; the literal Zig
`-> … !` row is zero because Zig return types follow the parameter list, so the
`\)\s*…!` form is the accurate error-union count.

### Representative anchors

- Error set and `errdefer`: `python/src/zigolean_dom.zig:19`
  `pub const Fail = error{ PyError, NoMemory, BadTape };`,
  `zigolean_dom.zig:497` `errdefer freeSlice(Node, nodes);`.
- Error-union return: `zigolean_json_ext.zig:343`
  `fn ensure(self: *Scratch, len: usize) Fail![]u8 {`.
- Optional types: `zigolean_dom.zig:37` `ob_item: ?[*]?*PyObject,`.
- `try` / `catch` / `orelse`: `zigolean_dom.zig:342`
  `const z = try cString(doc, start, len, scratch);`;
  `zigolean_json_ext.zig:319` `… .{ name, offset }, 0) catch "invalid json";`;
  `zigolean_json_ext.zig:283` `const raw = malloc(bytes) orelse`.
- `defer`: `zigolean_json_ext.zig:933` `defer view.deinit();`.
- `switch`: `zigolean_json_ext.zig:296` `return switch (reason) {`.
- `comptime` block / parameter: `zigolean_walk_matched.zig:25` `comptime {`;
  `zigolean_walk.zig:215` `inline fn numGrammar(comptime fast_num: bool, …)`.
- `extern fn`: `zigolean_dict_ext.zig:60` `extern fn PyArg_ParseTupleAndKeywords(…, ...) c_int;`.
- `enum` / `extern struct`: `zigolean_json_ext.zig:577`
  `const FrameKind = enum { array, object };`;
  `zigolean_walk.zig:96` `const loads_limits = extern struct {`.
- Pointers: `zigolean_dom.zig:63`
  `extern fn PyUnicode_FromStringAndSize(s: [*]const u8, n: isize) ?*PyObject;`;
  `zigolean_sink.zig:130` `extern fn leanllvm_json_s1_masks(p: [*]const u8, carry: *S1Carry, out: *S1Masks) void;`.
- Casts: `zigolean_fused_ext.zig:120` `const b: u8 = @intCast(c);`;
  `zigolean_dom.zig:181` `const ptr: [*]T = @ptrCast(@alignCast(raw));`;
  `zigolean_dom.zig:178` `if (len == 0) return @constCast(&[_]T{});`.
- Layout builtins: `zigolean_dom.zig:58`
  `if (@sizeOf(PyASCIIObject) != 40) @compileError("PyASCIIObject layout");`;
  `zigolean_json_ext.zig:100` `if (@offsetOf(PyTypeNamePrefix, "tp_name") != 24) @compileError(…);`.
- Loops / `break` / `continue`: `zigolean_dom.zig:225`
  `while (i < 4) : (i += 1) {`; `zigolean_dumps.zig:289`
  `for (sci[i..e_pos]) |ch| {`; `zigolean_fused_ext.zig:760`
  `inline for (0..ln) |e| {`.
- Recursion and first-order calls: `zigolean_fused_ext.zig:246` `parseValueHere`
  calls `parseObject`/`parseArray`, which call `parseValueHere`;
  `zigolean_tiny_ext.zig:83` `const result = try self.value();` and
  `value → array/object → value`.
- Struct-with-tag pattern replacing `union(enum)`: `zigolean_dom.zig:132`
  `const Tag = enum(u8) { … };` and `zigolean_dom.zig:145`
  `const Node = struct { aux: u64, len: u32, tag: Tag, flags: u8 };`.
- Function-pointer vtable: `zigolean_dumps.zig:76-79` `Owner` with
  `grow: *const fn (…) ?[*]u8` and `release: *const fn (…) void`.
- SIMD forms beyond the admitted lane-wise subset (unsupported):
  `zigolean_fused_ext.zig:462-503` (vector loads, `@ctz`, and vector
  compound assignment over blocks), and
  `zigolean_dumps.zig:754-755,786-793,966-994` (vector slicing, stores and
  other vector forms). The `isAscii` slice at `991-1004` uses
  `|=` and `@reduce(.Or, …)` and is now source-encoded and denoted.
- Float formatting (unsupported): `zigolean_dumps.zig:273`
  `pub fn keyFloatText(out: *[key_text_cap]u8, value: f64)` with
  `std.fmt.float.render`.
- `@intFromPtr` (unsupported): `zigolean_dumps.zig:387`
  `return @intFromPtr(p) - @intFromPtr(p_in) + len;`.

The census was produced by a `scidonia-investigator` task with observation-only
`bash`; the two decisive anchors (`inline for` at `zigolean_fused_ext.zig:760`
and the slice `for` at `zigolean_dumps.zig:289`) and the error-set anchor were
re-read from the working tree by the planner and match.

---

## 2. Unsupported features

Every item below is used by the fast path or reachable from it and is **not**
given semantics by Z0. A Z3/Z7 refinement that needs one must either avoid the
program path that uses it or extend the subset in a later item; it may not
assume it.

| Unsupported feature | Inventory evidence | Consequence for Z0 |
|---|---|---|
| SIMD forms beyond the admitted lane-wise subset (indexed vector-pointer loads, vector stores/arithmetic, vector reductions other than `@reduce(.Or, …)` on unsigned vectors, vector `@ctz`/`@clz`, vector compare/`@bitCast` outside the admitted forms) | `fused_ext:462-503`, `dumps:754-755,786-793,966-994`, `walk:222-226` | Vector types, `@splat`, lane-wise comparisons/bitwise ops, boolean-vector to same-width unsigned `@bitCast`, single-element pointer dereference loads of `@Vector(N, u8)`, unsigned-lane `@reduce(.Or, …)`, scalar unsigned nonzero `@ctz` (with `@ctz(0)` faulting `.undefinedValue`), and source `if` expressions are modeled; indexed vector-pointer loads, vector stores/arithmetic, other vector reductions, vector `@ctz`/`@clz` and other vector bitCasts remain outside the subset. |
| Float arithmetic, comparison and formatting | `dumps:270-355` (`keyFloatText`, `std.fmt.float.render`), `fused_ext`/`tiny_ext` `pow10` tables | `f64` is a 64-bit payload only. Float literals are elaborated to their bit pattern; no float arithmetic, comparison, or decimal rendering is modelled. |
| Arbitrary-precision integers / CPython `PyLong` conversion | `json_ext:532-534` (`PyLong_FromLongLong`, `std.math.minInt`) | big-int construction is an extern/oracle effect; no big-integer semantics. |
| `std.*` library semantics (`std.math.add/mul/maxInt`, `std.fmt.parseInt/bufPrint`, `std.mem.sliceAsBytes`, `std.math.isFinite`) | `dumps:135-153`, `json_ext:319,500,1000` | calls are either an oracle effect or an unmodelled constant. `@max`/`@min`/`@memcpy` are the only library-shaped builtins given semantics. |
| `@import` and cross-file name resolution | `fused_ext:48-50`, `json_ext:13-16`, `walk:8` | a `Program` is one flat list of `funcs`/`externs`; module imports are not modelled. |
| `@export`, `@extern`, `extern var`, `callconv` beyond a flag | `walk_matched:26-28`, `json_ext:128`, `json_ext:120-123` | entry wiring and symbol binding are outside the subset; `ExternDecl` records the signature only. |
| Function-pointer values and indirect calls through vtables | `dumps:76-79` (`Owner`), `dict_ext:28` (`PyCFunction`) | `Ty.fnPtr` and `Expr.callIndirect` exist, but the callee is resolved only through the `ExternOracle`; no first-class closure/context semantics. |
| Variadic extern calls | `dict_ext:60`, `json_ext:108` (`...`) | `ExternDecl.variadic` is recorded; the call is opaque to the oracle. |
| `@intFromPtr` / pointer-to-integer | `dumps:387,510`, `json_ext:1260-1265,1802,1828`, `sink:788` | the heap model has no address assignment; `@intFromPtr` is not modelled. Programs that rely on pointer identity/alignment through integers are outside the subset. |
| `anytype`, `comptime T: type` and type-returning comptime functions | `sink:263` `fn Ctx(comptime S: type) type`, `sink:448` `c: anytype` | type-generic instantiations must be listed as separate `Func`s; `anytype` is not modelled. |
| Comptime reflection (`@import("builtin").target…`, comptime string/struct parameters as runtime values) | `dom:98`, `sink:390-397`, `walk:298-305` | `comptime` parameters are monomorphized value parameters; `comptimeConst` covers target endianness only. |
| Tagged unions `union(enum)` | **0 occurrences** in the nine files | absent; not modelled. The fast path's `struct { tag: Tag, … }` with `enum(u8)` tags **is** modelled. |
| Anonymous / inferred error sets (`) !void`) | 90 occurrences, e.g. `json_ext:128` | elaboration resolves `!T` to the program's finite error universe; the semantics sees only explicit `errorUnion` sets. |
| `unreachable`, `@panic`, `@trap`, `@setRuntimeSafety` | not in the nine files | not modelled; semantic faults are the only failure channel. |
| `async`/`await`, threads, atomics, `volatile` | not in the nine files | not modelled. |
| `union`/`opaque`/`packed` layout beyond `extern struct` | `opaque` is representable as a `Ty` but never laid out | aggregate layout comes from `Program.layout`, an explicit ABI assumption; no C/declaration-order algorithm is fabricated. |

Two further modelling limits are stated rather than hidden:

- **Alignment.** `@alignCast` is the identity; alignment is not enforced by the
  heap model. Layout assertions (`@sizeOf`/`@offsetOf`) are checked against
  `Program.layout`.
- **Local aggregate lifetime.** Fixed arrays and structs declared in a function
  are modelled as fresh heap allocations (`State.nextAlloc`) dropped at the end
  of the declaring block. This reuses the existing heap model and makes `&local`
  uniform; it is not a claim about Zig's stack frame layout. The `Buffer`
  inline-storage lifetime used by the encoder is a Z5/Z7 obligation, not a Z0
  feature gap.

---

## 3. Module layout and exact imports

All files are new; no existing module is edited. The lakefile already globs
`Zigolean.*`, so no build-definition change is needed.

| Module | Exact `Imports` | Contents |
|---|---|---|
| `Zigolean/Theory/ZigSubset/Syntax.lean` | `Zigolean.Core.Span`, `Zigolean.Core.Local` | `ErrorSet`, `Ty`, type operations, `Pat`, mutual `Expr`/`Stmt`, `Func`, `ExternDecl`, `ComptimeAssertion`, `Program` |
| `Zigolean/Theory/ZigSubset/Values.lean` | `Zigolean.Core.Alloc`, `Zigolean.Theory.ZigSubset.Syntax` | `SVal`, `Val`, value typing, `Binding`, `Env` |
| `Zigolean/Theory/ZigSubset/Memory.lean` | `Zigolean.Semantics.Model.Basic`, `Zigolean.Theory.ZigSubset.Values` | pointer arithmetic, element loads/stores, single-element u8 vector dereference loads (`readElem?`/`readVec?`), subslice-to-pointer, cstring scan |
| `Zigolean/Theory/ZigSubset/Semantics.lean` | `Zigolean.Core.Span`, `Zigolean.Theory.ZigSubset.Memory` | `State`, `SemFault`, `ExternOracle`, `EvalRes`, `RunRes`, `Exit`, `eval`/`exec`/`call`/`runRaw` (the fuel-indexed executable semantics) |
| `Zigolean/Theory/ZigSubset/Contract.lean` | `Zigolean.Theory.ZigSubset.Semantics` | `Program.wf` and its helper checks, `Outcome`, `Program.run`, `Program.Denotes`, `SourceModel`, `Refines` (the source-program interface and the placeholder refinement for Z3/Z7) |
| `Zigolean/Theory/ZigSubset/Example.lean` | `Zigolean.Theory.ZigSubset.Contract` | sanitized example programs and their properties |
| `Zigolean/Theory/ZigSubset/Witness.lean` | `Zigolean.Theory.ZigSubset.Basic` | `example` non-triviality witnesses and `#print axioms` for every closed theorem |
| `Zigolean/Theory/ZigSubset/Basic.lean` | `Syntax`, `Values`, `Memory`, `Semantics`, `Contract`, `Example` | aggregator; excludes `Witness`, following the repository's `Basic` convention |

Dependency DAG of modules: `Syntax → Values → Memory → Semantics → Contract →
Example → Witness`; `Basic` imports the first six.

---

## 4. Declarations

The exact Lean declarations are the scaffold target. Names below are the names
the ledger statements use; a prover transcribing them must keep the names and
types.

### 4.1 `Syntax.lean`

```lean
namespace Zigolean.Theory.ZigSubset

abbrev Span     := Zigolean.Core.Span
abbrev LocalId  := Zigolean.Core.LocalId
abbrev Mutability := Zigolean.Core.Mutability

abbrev ErrorSet := List String
def ErrorSet.union (a b : ErrorSet) : ErrorSet :=
  a ++ b.filter (fun e => !a.contains e)

inductive Ty where
  | unit
  | bool
  | int (signed : Bool) (bits : Nat)
  | f64
  | opaque
  | slice (isConst : Bool) (elem : Ty)
  | manyPtr (isConst : Bool) (elem : Ty)
  | sentinelPtr (isConst : Bool) (elem : Ty)      -- [*:0]T
  | ptr (isConst : Bool) (elem : Ty)              -- *T
  | optional (elem : Ty)                          -- ?T
  | errorUnion (errs : ErrorSet) (ok : Ty)        -- E!T
  | array (n : Nat) (elem : Ty)                   -- [N]T
  | strct (name : String) (isExtern : Bool) (fields : List (String × Ty))
  | enumTy (name : String) (backing : Ty) (variants : List (String × Nat))
  | fnPtr (params : List Ty) (ret : Ty) (cCall : Bool)
deriving Repr, BEq, DecidableEq
```

Type aliases pinned to the x86-64 SysV target: `u8/u32/u64` are `int false 8/32/64`;
`usize` is `int false 64`; `isize` is `int true 64`; `c_int`/`c_uint` are
`int true/false 32`; `c_long`/`c_ulong` and `c_longlong`/`c_ulonglong` are
`int true/false 64`; `c_char` is `int false 8`. `Ty.bits`, `Ty.bytes`,
`Ty.maxValue`, `Ty.isInt`, `Ty.isSlice`, `Ty.isPointer`, `Ty.isErrorUnion`,
`Ty.isOptional`, `Ty.isAggregate`, and `Ty.wf` are total definitions.
`Ty.byteSize?` and `Ty.alignOf?` are partial: they return `some` for scalars,
pointers, slices, arrays of sized elements, enums over sized backings, and
optionals of those, and `none` for `strct`, `errorUnion`, `optional` of an
aggregate, and `opaque`. Aggregate layout is not computed; it is an explicit ABI
fact in `Program.layout`.

```lean
inductive BinOp where
  | add | sub | addWrap | subWrap | mul | mulWrap
  | eq | ne | lt | le | gt | ge
  | and | or
  | bitAnd | bitOr | bitXor | shl | shr
inductive UnOp where | not | neg | bitNot
inductive CastKind where
  | ascribe | intCast | truncate | bitCast | ptrCast | alignCast | constCast
inductive Coercion where
  | arrayToSlice | arrayToManyPtr | manyPtrToSlice | mutToConstSlice
  | ptrToManyPtr | widenInt | sameWidthInt | toUnit
inductive Builtin where
  | sizeOf | offsetOf | memcpy | max | min | splat | ctz
inductive Pat where
  | intExact (n : Nat) | intRange (lo hi : Nat) | enumVariant (name : String)
  | errorName (name : String) | else_
deriving Repr, BEq, DecidableEq
```

The wrapping operators `+%`, `-%`, and `*%` are `addWrap`, `subWrap`, and
`mulWrap`: on equal-width unsigned operands they reduce modulo `2^w`. The
pinned `digitRun` and `digitValue` source slices exercise `-%`, `+%`, and `*%`
together with mixed-width shifts and `@ctz`; their source-to-model denotations
live in `Zigolean.Theory.ZigSubset.SourceClosure.DigitOps`.

```lean
mutual
  inductive Expr where
    | unitLit (s : Span)
    | boolLit (s : Span) (b : Bool)
    | intLit (s : Span) (v : Nat)
    | f64Lit (s : Span) (bits : UInt64)
    | errLit (s : Span) (e : String)
    | nullLit (s : Span)
    | undefinedLit (s : Span)
    | local (s : Span) (x : LocalId)
    | binop (s : Span) (op : BinOp) (a b : Expr)
    | unop (s : Span) (op : UnOp) (e : Expr)
    | coerce (s : Span) (c : Coercion) (e : Expr)
    | index (s : Span) (e i : Expr)
    | len (s : Span) (e : Expr)
    | subslice (s : Span) (e lo hi : Expr)
    | field (s : Span) (e : Expr) (name : String)
    | unwrapOpt (s : Span) (e : Expr)
    | orelseE (s : Span) (e d : Expr)
    | catchE (s : Span) (e : Expr) (x : LocalId) (d : Expr)
    | tryE (s : Span) (e : Expr)
    | switchE (s : Span) (scrut : Expr) (arms : List (Pat × Expr)) (def : Option Expr)
    | call (s : Span) (name : String) (args : List Expr)
    | callExtern (s : Span) (name : String) (args : List Expr)
    | callIndirect (s : Span) (callee : Expr) (args : List Expr)
    | builtin (s : Span) (b : Builtin) (args : List Expr)
    | typeRef (s : Span) (ty : Ty)
    | structLit (s : Span) (tyName : Option String) (fields : List (String × Expr))
    | arrayLit (s : Span) (elems : List Expr)
    | addrOf (s : Span) (e : Expr)
    | deref (s : Span) (e : Expr)
    | cast (s : Span) (k : CastKind) (e : Expr)
    | comptimeConst (s : Span) (name : String)
  inductive Stmt where
    | skip (s : Span)
    | seq (s : Span) (a b : Stmt)
    | decl (s : Span) (m : Mutability) (x : LocalId) (ty : Ty) (init : Expr) (body : Stmt)
    | assign (s : Span) (x : LocalId) (rhs : Expr)
    | store (s : Span) (base idx rhs : Expr)
    | storeField (s : Span) (base : Expr) (field : String) (rhs : Expr)
    | block (s : Span) (body : Stmt)
    | ite (s : Span) (cond : Expr) (then_ else_ : Stmt)
    | ifOpt (s : Span) (scrut : Expr) (x : LocalId) (then_ else_ : Stmt)
    | while (s : Span) (cond : Expr) (cont : Option Expr) (body : Stmt)
    | forIn (s : Span) (slice : Expr) (elem : Ty) (x : LocalId) (body : Stmt)
    | inlineFor (s : Span) (n : Nat) (x : LocalId) (body : Stmt)
    | brk (s : Span)
    | cont (s : Span)
    | ret (s : Span) (e : Expr)
    | tryStmt (s : Span) (e : Expr) (x : LocalId) (body : Stmt)
    | switchStmt (s : Span) (scrut : Expr) (arms : List (Pat × Stmt)) (def : Option Stmt)
    | deferStmt (s : Span) (body : Stmt)
    | errdeferStmt (s : Span) (body : Stmt)
    | exprStmt (s : Span) (e : Expr)
    | comptimeCheck (s : Span) (cond : Bool) (msg : String)
end
```

Typing consequences that are definitions, not theorem items:

- `tryE e` at `T` when `e : errorUnion E T`; `catchE e x d` at `T` when
  `e : errorUnion E T`, `x : errorUnion E T` in `d` (the error payload), and
  `d : T`; `orelseE e d` at `T` when `e : optional T` and `d : T`;
  `unwrapOpt e` at `T` when `e : ?T`; `ifOpt` binds the optional payload.
- `switchE`/`switchStmt` require every arm result to agree and a `Pat` for each
  scrutinee form; `Pat.intRange lo hi` matches `lo ≤ n ≤ hi`.
- `@as` is `cast .ascribe`; `@sizeOf`/`@offsetOf` are `builtin` over
  `typeRef`, and on aggregates they are checked against `Program.layout`;
  `@compileError` is `comptimeCheck false msg` and is rejected by `Program.wf`.
- `inlineFor n x body` unrolls `body` with `x = 0 … n-1`; `forIn s elem x body`
  iterates a slice/array with `x` bound to element `i` at type `elem`.

```lean
structure Param where
  span : Span
  id : LocalId
  ty : Ty

structure Func where
  span : Span
  name : String
  params : List Param
  ret : Ty
  body : Stmt

structure ExternDecl where
  name : String
  params : List Ty
  ret : Ty
  variadic : Bool
  cCall : Bool

structure LayoutEntry where
  size : Nat
  offsets : List (String × Nat)

abbrev LayoutTable := List (String × LayoutEntry)

inductive ComptimeAssertion where
  | sizeOfEq (ty : Ty) (n : Nat)
  | offsetOfEq (typeName : String) (field : String) (n : Nat)
  | notCompileError (cond : Bool)

structure Program where
  funcs : List Func
  externs : List ExternDecl
  asserts : List ComptimeAssertion
  layout : LayoutTable
  entry : String
```

`ComptimeAssertion.holds (layout : LayoutTable) : ComptimeAssertion → Bool`
checks `sizeOfEq ty n` against `Ty.byteSize? ty` or, for `strct name …`, the
layout entry for `name`; it checks `offsetOfEq typeName field n` against that
entry's `offsets`. `Program.layoutOk` requires every offset to lie within its
entry's `size`.

`Func.wf` checks parameter/return well-formedness and `Stmt.wf` under the
parameter context; `Expr.wf`/`Stmt.wf` carry the source spans, resolve locals,
and enforce the typing consequences above. The `Program`-level interface —
`Program.namesUnique`, `Program.entryOk`, `Program.externsOk`,
`Program.layoutOk`, and `Program.wf` — is defined in `Contract.lean` over these
syntax definitions.

### 4.2 `Values.lean`

```lean
namespace Zigolean.Theory.ZigSubset

inductive SVal where
  | unit
  | bool (b : Bool)
  | int (signed : Bool) (bits : Nat) (v : Nat)
  | f64 (bits : UInt64)
deriving Repr, DecidableEq

inductive Val where
  | scalar (v : SVal)
  | slice (d : SliceDesc) (elem : Ty)
  | manyPtr (d : PtrDesc) (elem : Ty)
  | singlePtr (d : PtrDesc) (elem : Ty)
  | opt (v : Option Val)
  | err (e : String)
  | ok (v : Val)
  | enum (name variant : String) (n : Nat)
  | strct (name : String) (fields : List (String × Val))
  | fnPtr (name : String)
deriving Repr, DecidableEq
```

`Val.ty?`, `Val.ofIntAt?`, `Val.asNat?`, `Val.asOpt?`, `Val.asErr?` are total.
The descriptor in `slice`/`manyPtr`/`singlePtr` is byte-oriented (`SliceDesc`
and `PtrDesc` reuse `Zigolean.Core.Alloc` unchanged), and the element `Ty`
records the logical element type the descriptor's `Core.Ty` cannot express —
`Node`, `?*PyObject`, `u8`. `Val.ty?` reconstructs the source type from the
element. `Binding` is `{ id : LocalId, val : Val, «mut» : Mutability }`; `Env`
is `List Binding`; `Env.lookup`, `Env.assign?`, `Env.drop`, `Env.push`,
`Env.ofParams` follow the existing `Semantics.Exec` idiom but with `Val`.

### 4.3 `Memory.lean`

Imports the model and reuses `Heap`, `Alloc`, `Slice`, `Ptr`, `MemFault`,
`Slice.read?`, `Slice.write?`, `Ptr.read?`, `Ptr.write?`, `Slice.subslice?`.

```lean
namespace SliceOps
def readElem? (s : Slice) (elem : Ty) (h : Heap) (i : Nat) : Except AccessFault Val
def writeElem? (s : Slice) (elem : Ty) (h : Heap) (i : Nat) (v : Val) :
    Except AccessFault Heap
end SliceOps

namespace PtrOps
def scale (p : PtrDesc) (i : Nat) : Nat := p.offset + i * p.elem.bytes
def add? (p : PtrDesc) (n : Nat) : Option PtrDesc
def sub? (p : PtrDesc) (n : Nat) : Option PtrDesc
def toSlice? (p : PtrDesc) (len : Nat) : Option Slice
def readVal? (p : PtrDesc) (elem : Ty) (h : Heap) (i : Nat) : Except AccessFault Val
def writeVal? (p : PtrDesc) (elem : Ty) (h : Heap) (i : Nat) (v : Val) :
    Except AccessFault Heap
def readVecU8Aux (bp : PtrDesc) (h : Heap) (lanes k : Nat) :
    Except AccessFault (List Val)
def readVec? (p : PtrDesc) (lanes : Nat) (laneTy : Ty) (h : Heap) :
    Except AccessFault Val
def readElem? (p : PtrDesc) (elem : Ty) (h : Heap) : Except AccessFault Val
def cstring? (p : PtrDesc) (h : Heap) : Except AccessFault (List UInt8)
end PtrOps
```

`add?`/`sub?` check representability at `usize`; element addressing is
`scale`; scalar pointer addition is reachable through `evalBin .add` for
unsigned integer pointees whose byte width the descriptor model can carry
(`u8`, `u32`, or `u64`), and only when the carried pointee's `byteSize?` equals
the descriptor stride. `readVal?` returns a `Val` at the generic element `elem`, not at the
descriptor's `Core.Ty`. A descriptor used for a generic element carries
`elem := .u8` so its byte offset is the address; scalar elements delegate to
the model's `Ptr.read?`/`Ptr.write?` on a matching scalar descriptor, and
aggregate elements are assembled from `elem` bytes using `Ty.byteSize?` and the
`Program.layout` offsets. `readElem?` dispatches vector elements to `readVec?`,
which reads the contiguous byte lanes of a single-element pointer dereference
for `@Vector(N, u8)` through `readVecU8Aux`; indexed vector-pointer loads remain
outside the subset. `cstring?` scans until NUL within the allocation extent and
faults `outOfBounds`/`deadAllocation`/`uninitializedRead` through `AccessFault`.
`SliceOps.readElem?`/`writeElem?` take the element `Ty` and route through
`PtrOps` so element width, bounds, initialisation and constness checks are the
model's.

### 4.4 `Semantics.lean`

```lean
namespace Zigolean.Theory.ZigSubset

structure State where
  env       : Env
  heap      : Heap
  nextAlloc : Nat

inductive SemFault where
  | mem (f : MemFault)
  | overflow | underflow | nullUnwrap
  | unboundLocal (x : LocalId) | constAssign (x : LocalId)
  | typeMismatch | badField (name : String) | badEnum (name : String)
  | unmodeledExtern (name : String)
deriving Repr, DecidableEq

structure ExternOracle where
  call : String → List Val → Heap → Option (Except String (Val × Heap))
def ExternOracle.never : ExternOracle := ⟨fun _ _ _ => none⟩

inductive EvalRes where
  | ok (v : Val) (st : State)
  | err (e : String) (st : State)
  | fault (f : SemFault)
  | exhausted
deriving Repr

inductive RunRes where
  | ok (v : Val) (st : State)
  | err (e : String) (st : State)
  | fault (f : SemFault)
  | exhausted
deriving Repr

inductive Exit where
  | normal (st : State)
  | returned (v : Val) (st : State)
  | errored (e : String) (st : State)
  | broke (st : State)
  | continued (st : State)
  | faulted (f : SemFault)
  | exhausted
deriving Repr

def eval (p : Program) (o : ExternOracle) : Nat → State → Expr → EvalRes
def exec (p : Program) (o : ExternOracle) : Nat → State → Stmt → Exit
def call (p : Program) (o : ExternOracle) : Nat → String → List Val → RunRes
def runRaw (p : Program) (o : ExternOracle) : Nat → List Val → RunRes
```

`eval`/`exec`/`call` are the mutual fuel-indexed functions
(`termination_by fuel`); every recursive call passes a smaller fuel. They are
ordinary functions, so determinism is by construction and needs no separate
step relation.

**Exit discipline.** `exec` returns one `Exit` per statement. `seq` sequences;
`decl`/`assign`/`store`/`storeField` complete `normal`; `block` runs its body
with a fresh defer stack; `ite`/`ifOpt`/`switchStmt` propagate; `while` consumes
`continued` by evaluating the optional continue expression and re-testing,
and consumes `broke` by completing normally; `forIn`/`inlineFor` consume
`continued` by advancing; `ret` produces `returned`; `tryStmt` evaluates its
expression, binds the payload on `ok`, and produces `errored` on `err`;
`exprStmt` discards an `ok` and propagates `err`/`fault`; `brk`/`cont` produce
`broke`/`continued`. Any expression position that yields `EvalRes.err`
propagates to `Exit.errored` at the enclosing statement; `EvalRes.fault`
becomes `Exit.faulted`; `EvalRes.exhausted` becomes `Exit.exhausted`.

**Defers.** Each block carries its `defer`/`errdefer` statements in a stack. On
any block exit the stack is run last-in-first-out; `defer` runs on every exit,
`errdefer` runs only when the exit is `errored`. A semantic fault is not a Zig
error, so `errdefer` does not run on `faulted`. A non-`normal` exit from a defer
replaces the pending exit.

**Raw entry.** `runRaw` binds `args` to `p.entry`'s parameters and runs it from
`{ env := [], heap := Heap.empty, nextAlloc := 0 }`. `Outcome`,
`Program.run`, and `Program.Denotes` are defined in `Contract.lean`, which maps
`runRaw`'s `RunRes` to an observable outcome.

**Calls.** `call` binds evaluated arguments to a function's parameters by
position, runs the body with a fresh defer stack, and interprets the body exit:
`returned (Val.err e)` or `errored e` on an error-union return type becomes
`RunRes.err e`; `returned v` otherwise becomes `RunRes.ok v`; fall-off is
`ok Val.unit` only when the return type is `unit`, else a `typeMismatch` fault.
Recursion is by function name in `Program.funcs`; recursion depth is bounded by
the fuel.

**Extern calls.** `Expr.callExtern name args` evaluates the arguments and asks
`o.call name args h`; `some (.ok (v, h'))` is the result, `some (.error e)` is a
Zig error, and `none` is `SemFault.unmodeledExtern name`. `Expr.callIndirect`
evaluates the callee to `Val.fnPtr name` and uses the same oracle entry. The
oracle is an ordinary total function, never an axiom; `ExternOracle.never`
makes every extern call an `unmodeledExtern` fault.

**Typing consequences as definitions.** `try`/`catch`/`orelse` are implemented
exactly against the `Val.opt`/`Val.err`/`Val.ok` representations: `orelseE`
selects the payload of `some` and evaluates the default on `none`; `catchE`
returns the payload of `ok` and evaluates the default with the error bound on
`err`; `tryE` returns the payload of `ok` and an `EvalRes.err` on `err`.
`unwrapOpt` on `none` is `SemFault.nullUnwrap`.

### 4.5 `Contract.lean`

```lean
namespace Zigolean.Theory.ZigSubset

inductive Outcome where
  | returned (v : Val) (h : Heap)
  | errored (e : String) (h : Heap)
  | faulted (f : SemFault)
  | exhausted
deriving Repr, DecidableEq

def Program.run (p : Program) (o : ExternOracle) (fuel : Nat) (args : List Val) : Outcome :=
  match runRaw p o fuel args with
  | .ok v st   => .returned v st.heap
  | .err e st  => .errored e st.heap
  | .fault f   => .faulted f
  | .exhausted => .exhausted

def Program.Denotes (p : Program) (o : ExternOracle) (args : List Val)
    (out : Outcome) : Prop :=
  ∃ fuel, Program.run p o fuel args = out

def Program.wf (p : Program) : Bool :=
  p.namesUnique && p.entryOk && p.funcs.all Func.wf &&
    p.externsOk && p.layoutOk &&
    p.asserts.all (ComptimeAssertion.holds p.layout)

structure SourceModel where
  Obs : Type
  beh : List Val → Set Obs

def Refines (p : Program) (o : ExternOracle) (m : SourceModel)
    (view : Outcome → Option m.Obs) : Prop :=
  ∀ args, ∃ out, Program.Denotes p o args out ∧ out ≠ Outcome.exhausted ∧
    ∃ x, view out = some x ∧ x ∈ m.beh args
```

`Refines` is a definition, not an axiom, and is explicitly a placeholder for
Z3/Z7. The doc comment on `Refines` states: **no shipped parser, encoder, sink,
DOM, or builder is claimed to refine any `SourceModel` in this item.** Z3 and Z7
supply the `Program`, the `SourceModel`, the `view`, the extern oracle, and the proof; Z0 supplies only the relation's shape and the deterministic execution it
is stated over. `Program.namesUnique`, `Program.entryOk`, `Program.externsOk`,
and `Program.layoutOk` are the decidable helper checks `Program.wf` composes.

---

## 5. Formalization ledger

> **As-built note.** §9 records the closure status and the declarations that
> actually compiled. Where an item below says `Evidence: pending`, §9 governs:
> `X1`–`X5` and `R1` are open, `W1` is partial/blocked on `X1`, `X2`, `X4`, and
> `X5`, only `addOrZero` is defined in `Example.lean` (so `X3`–`X5` have no
> concrete program), and the `Denotes`/`Refines` shapes in §5 are superseded by
> the heap-exposing definitions in §9.

All items are Lean declarations in the modules above. `Owner` is the role
answering for the item; `Evidence` is `pending (Witness.lean)` until the remote
kernel check and the per-item review accept it. Every closed theorem must report axioms
within `{propext, Classical.choice, Quot.sound}` (repository `AGENTS.md`); no
`sorryAx`, no `native_decide`, no new axiom. `Witness` names the concrete
instance or `example` that shows the statement is not vacuous; all witness
`example`s live in `Witness.lean` except the def bodies. The
journal/request-artifact gate is not enabled for this planner task, so each
`Source` cites the original Z0 assignment delivered in task context rather than
an artifact locator.

- **Z0-C1** — `Program.run`: the source-level entry point
  Owner: prover
  Source: user's Z0 assignment, task context: "define a minimal but honest formal Zig subset"
  Kind: concrete
  Statement:
  ```lean
  def Program.run (p : Program) (o : ExternOracle) (fuel : Nat) (args : List Val) : Outcome
  ```
  Realized by: —
  Module: `Zigolean/Theory/ZigSubset/Contract.lean`
  Imports: `Zigolean.Theory.ZigSubset.Semantics`
  Depends on: Z0-I2
  Why: Z3/Z7 refine against the source program's observable outcome; `run` is that outcome for an entry function and an extern oracle.
  Witness: `addOrZeroProgram.run ExternOracle.never 8 [Val.opt none]` computes (used by Z0-X2).
  Allowed axioms: — (definition; any theorem citing it inherits the allowed set)
  Evidence: pending (Witness.lean)

- **Z0-C2** — `Program.Denotes`: terminating executions of a program
  Owner: prover
  Source: user's Z0 assignment, task context: "runtime values, state, and operational semantics"
  Kind: concrete
  Statement:
  ```lean
  def Program.Denotes (p : Program) (o : ExternOracle) (args : List Val)
      (v : Val) (h : Heap) : Prop :=
    ∃ fuel st, runRaw p o fuel args = .ok v st ∧ st.heap = h

  def Program.DenotesError (p : Program) (o : ExternOracle) (args : List Val)
      (e : Nat) (h : Heap) : Prop :=
    ∃ fuel st, runRaw p o fuel args = .err e st ∧ st.heap = h
  ```
  Realized by: —
  Module: `Zigolean/Theory/ZigSubset/Contract.lean`
  Imports: `Zigolean.Theory.ZigSubset.Semantics`
  Depends on: Z0-C1
  Why: the example properties and `Refines` must state liveness without committing to a particular fuel numeral; `Denotes` existentially quantifies the interpreter fuel.
  Witness: Z0-X1 and Z0-X2 each exhibit a fuel for `addOrZeroProgram`.
  Allowed axioms: — (definition)
  Evidence: pending (Witness.lean)

- **Z0-S1** — `Program.wf` includes the comptime assertions
  Owner: prover
  Source: user's Z0 assignment, task context: "the comptime subset actually used"
  Kind: concrete
  Statement:
  ```lean
  theorem Program.wf_comptime {p : Program} (h : p.wf = true) :
      p.asserts.all (ComptimeAssertion.holds p.layout) = true
  ```
  Realized by: —
  Module: `Zigolean/Theory/ZigSubset/Contract.lean`
  Imports: `Zigolean.Theory.ZigSubset.Semantics`
  Depends on: —
  Why: `@sizeOf`/`@offsetOf`/`@compileError` blocks (`zigolean_dom.zig:57-99`, `zigolean_json_ext.zig:74-100`) are compile-time layout checks; a well-formed program carries them as side conditions checked against `Program.layout`.
  Witness: any `Program` with one `sizeOfEq` assertion that holds.
  Allowed axioms: `propext`, `Classical.choice`, `Quot.sound`
  Evidence: pending (Witness.lean)

- **Z0-S2** — `Program.wf` includes body typing
  Owner: prover
  Source: user's Z0 assignment, task context: "syntax, runtime values, state, and operational semantics for exactly the features the fast path uses"
  Kind: concrete
  Statement:
  ```lean
  theorem Program.wf_bodies {p : Program} (h : p.wf = true) :
      p.funcs.all (Func.wf p) = true
  ```
  Realized by: —
  Module: `Zigolean/Theory/ZigSubset/Contract.lean`
  Imports: `Zigolean.Theory.ZigSubset.Semantics`
  Depends on: —
  Why: every function in the inventory is typed (`465` `fn` declarations); the semantics assumes well-typed bodies, so the static contract must expose that fact.
  Witness: the `addOrZero` function is well formed.
  Allowed axioms: `propext`, `Classical.choice`, `Quot.sound`
  Evidence: pending (Witness.lean)

- **Z0-V1** — integer value construction has the requested type
  Owner: prover
  Source: user's Z0 assignment, task context: "pointers, slices, optionals, error sets/error unions"
  Kind: concrete
  Statement:
  ```lean
  theorem Val.ofIntAt?_ty {t : Ty} {n : Nat} {s : Bool} {b : Nat}
      (ht : t = .int s b) (hn : n < 2 ^ b) :
      (Val.ofIntAt? t n).bind Val.ty? = some (some t)
  ```
  Realized by: —
  Module: `Zigolean/Theory/ZigSubset/Values.lean`
  Imports: `Zigolean.Core.Alloc`, `Zigolean.Theory.ZigSubset.Syntax`
  Depends on: —
  Why: arithmetic and casts (`415` `@intCast`, `5` `@truncate`, `288` `@as`) produce in-range integer values; the evaluator's type discipline depends on this fact. Expected proof: one line, `by cases t <;> simp_all [Val.ofIntAt?, Val.ty?]`.
  Witness: `Val.ofIntAt? (Ty.int false 32) 7`.
  Allowed axioms: `propext`, `Classical.choice`, `Quot.sound`
  Evidence: pending (Witness.lean)


- **Z0-M2** — a const pointer write is the read-only fault
  Owner: prover
  Source: user's Z0 assignment, task context: "memory (loads/stores through slices and pointers, bounds/initialisation/constness)"
  Kind: concrete
  Statement:
  ```lean
  theorem Ptr.write?_const {p : PtrDesc} (hc : p.isConst = true)
      (h : Heap) (i v : Nat) :
      Ptr.write? p h i v = .error .readOnlyWrite
  ```
  Realized by: —
  Module: `Zigolean/Theory/ZigSubset/Memory.lean`
  Imports: `Zigolean.Semantics.Model.Basic`, `Zigolean.Theory.ZigSubset.Values`
  Depends on: —
  Why: `[]const u8`/`*const T` limits writes (`zigolean_dom.zig:153` `doc: [*]const u8`); constness is a checked premise, not an assumption. Expected proof: one line, `by simp [Ptr.write?, Ptr.writeFault?, hc]`.
  Witness: `Ptr.write? ⟨0,0,.u8,true,false⟩ Heap.empty 0 0`.
  Allowed axioms: `propext`, `Classical.choice`, `Quot.sound`
  Evidence: pending (Witness.lean)

- **Z0-M3** — subslicing preserves identity and offset/length
  Owner: prover
  Source: user's Z0 assignment, task context: "memory (loads/stores through slices and pointers, bounds/initialisation/constness)"
  Kind: concrete
  Statement:
  ```lean
  theorem Slice.subslice?_sound {s : Slice} {lo hi : Nat} {s' : Slice}
      (h : Slice.subslice? s lo hi = .ok s') :
      s'.alloc = s.alloc ∧ s'.offset = s.offset + lo ∧
        s'.length = hi - lo ∧ s'.mode = s.mode
  ```
  Realized by: —
  Module: `Zigolean/Theory/ZigSubset/Memory.lean`
  Imports: `Zigolean.Semantics.Model.Basic`, `Zigolean.Theory.ZigSubset.Values`
  Depends on: —
  Why: subslicing (`zigolean_dumps.zig:289`, `zigolean_json_ext.zig:1000`) must keep the allocation identity so aliasing and framing are preserved. Expected proof: one line, `by unfold Slice.subslice? at h ⊢; split at h <;> simp_all [Slice.subBounds]`.
  Witness: `Slice.subslice? ⟨0,0,8,.readOnly⟩ 2 5`.
  Allowed axioms: `propext`, `Classical.choice`, `Quot.sound`
  Evidence: pending (Witness.lean)

- **Z0-I1** — `Refines`: the placeholder refinement relation for Z3/Z7
  Owner: planner
  Source: user's Z0 assignment, task context: "a *placeholder* refinement relation for Z3/Z7"
  Kind: interface
  Statement:
  ```lean
  structure SourceModel where
    admits : List Val → Prop
    beh : List Val → Val → Heap → Prop
    refusals : List Val → Nat → Heap → Prop

  def Refines (p : Program) (o : ExternOracle) (m : SourceModel) : Prop :=
    ∀ args, m.admits args →
      (∃ v h, p.Denotes o args v h ∧ m.beh args v h) ∨
      (∃ e h, p.DenotesError o args e h ∧ m.refusals args e h)
  ```
  Realized by: Z0-R1
  Module: `Zigolean/Theory/ZigSubset/Contract.lean`
  Imports: `Zigolean.Theory.ZigSubset.Semantics`
  Depends on: Z0-C1, Z0-C2, Z0-I2
  Why: Z3 (parser) and Z7 (encoder) must relate a source program to an algorithm model; `Refines` is the interface they prove, and its doc comment states that no shipped parser/encoder refinement is claimed by Z0.
  Witness: the realizability item Z0-R1.
  Allowed axioms: `propext`, `Classical.choice`, `Quot.sound`
  Evidence: pending (Witness.lean)

- **Z0-I2** — `ExternOracle`: the extern-call assumption
  Owner: planner
  Source: user's Z0 assignment, task context: "the extern/C ABI declarations and calls"
  Kind: interface
  Statement:
  ```lean
  structure ExternOracle where
    call : Nat → List Val → Heap → Option (Except Nat (Val × Heap))
  ```
  Realized by: pending (definition `ExternOracle.never`, no separate ledger item)
  Module: `Zigolean/Theory/ZigSubset/Semantics.lean`
  Imports: `Zigolean.Core.Span`, `Zigolean.Theory.ZigSubset.Memory`
  Depends on: —
  Why: the inventory has `105` `extern fn` declarations (CPython ABI, lean-llvm/library calls, `malloc`/`free`); they are an explicit external assumption, not axioms. The oracle is an ordinary total function, and `none` is the unmodelled case.
  Witness: the definition `ExternOracle.never` (no separate ledger item).
  Allowed axioms: `propext`, `Classical.choice`, `Quot.sound`
  Evidence: pending (Witness.lean)

- **Z0-R1** — `example_refines`: the sanitized example realizes `Refines`
  Owner: prover
  Source: user's Z0 assignment, task context: "a small sanitized pure example"
  Kind: concrete
  Statement:
  ```lean
  theorem example_refines :
      Refines addOrZeroProgram ExternOracle.never addOrZeroModel outcomeView
  ```
  Realized by: —
  Module: `Zigolean/Theory/ZigSubset/Example.lean`
  Imports: `Zigolean.Theory.ZigSubset.Contract`
  Depends on: Z0-I1, Z0-X1, Z0-X2
  Why: realizability witness for the `Refines` interface: a genuinely inhabited model for the sanitized example only, never for shipped code; the example uses no heap or extern call, so the interface is not an empty `Prop`.
  Witness: the two branch instances in Z0-W1, which instantiate both behaviours of `addOrZeroModel`.
  Allowed axioms: `propext`, `Classical.choice`, `Quot.sound`
  Evidence: pending (Witness.lean)

- **Z0-X1** — `addOrZero` returns the payload of `some` (open)
  Statement (not compiled; the `Example.lean` scaffold is defined, the proof is open):
  ```lean
  theorem addOrZero_some :
      (addOrZeroProgram.run ExternOracle.never 32 [some7]).returns v7 = true
  ```
  Module: `Zigolean/Theory/ZigSubset/Example.lean`; Depends on: Z0-C2; Evidence: open.

- **Z0-X2** — `addOrZero` returns `0` on `none` (open)
  ```lean
  theorem addOrZero_none :
      (addOrZeroProgram.run ExternOracle.never 32 [nonev]).returns v0 = true
  ```
  Module: `Zigolean/Theory/ZigSubset/Example.lean`; Depends on: Z0-C2; Evidence: open.

- **Z0-X3** — `subChecked` underflow (open; program not defined)
- **Z0-X4** — `subOr` catches the error (open; program not defined)
- **Z0-X5** — `subOr` returns the difference (open; program not defined)

  `subChecked`/`subOr` appear only as prose; `Example.lean` defines only
  `addOrZero`. Their statements are not part of the compiled tree.

- **Z0-W1** — witness bundle (partial/blocked)
  The proved `example`s and axiom census in `Witness.lean` cover
  `Val.ofIntAt?_ty`, `Ptr.write?_const`, `Slice.subslice?_sound`, and the two
  `Program.wf` projections. `W1` as specified is **blocked** on `Z0-X1`,
  `Z0-X2`, `Z0-X4`, and `Z0-X5`; it is not closed by the cheap witnesses.
  Depends on: Z0-X1, Z0-X2, Z0-X4, Z0-X5, Z0-S1, Z0-S2; Evidence: partial.

### Scaffold wavefronts and staging order

Wave 1: `Z0-S1`, `Z0-S2`, `Z0-V1`, `Z0-M2`, `Z0-M3`, `Z0-I2`
(cite no ledger statement; `Z0-S1`/`Z0-S2` live in `Contract.lean` and are ready
once that module is scaffolded). Wave 2: `Z0-C1`, `Z0-C2`
(cite `Z0-I2`/`Z0-C1`). Wave 3: `Z0-I1`. Wave 4: `Z0-X1`–`Z0-X5`.
Wave 5: `Z0-R1`. Wave 6: `Z0-W1`. Staging is serialized in dependency order;
proof development may run in parallel within a wave.

---

## 6. Example design (`Example.lean`)

The example is sanitized and pure: no heap allocation, no extern call, no
SIMD, no float. `Example.lean` defines **only** `addOrZero`
(`fn addOrZero(a: ?u32) u32 { return a orelse 0; }`). The following are prose
only and are **not** defined in the compiled tree:

```zig
// fn subChecked(a: u32, b: u32) error{Underflow}!u32 {
//     if (b > a) return error.Underflow;
//     return a - b;
// }
// fn subOr(a: u32, b: u32) u32 { return subChecked(a, b) catch 0; }
```

`subChecked`, `subOr`, `subProgram`, `addOrZeroModel`, `outcomeView`, and
`example_refines` are absent. Their ledger items (`X3`–`X5`, `R1`) are open;
`X1`/`X2` are open statements about `addOrZero`; `W1` is partial/blocked on
`X1`, `X2`, `X4`, `X5`. The cheap proved witnesses in `Witness.lean` are
`Val.ofIntAt?_ty`, `Ptr.write?_const`, `Slice.subslice?_sound`, and the two
`Program.wf` projections. The open statements use the built
`Denotes`/`Refines`/`Outcome.returns` shapes, not the pre-change shapes.

`Witness.lean` contains exactly three `example`s
(`Val.ofIntAt?_ty`, `Ptr.write?_const`, `Slice.subslice?_sound`) and five
`#print axioms` commands (`Val.ofIntAt?_ty`, `Ptr.write?_const`,
`Slice.subslice?_sound`, `Program.wf_comptime`, `Program.wf_bodies`). It does
not contain the example-run witnesses. Expected output for each closed
theorem is a subset of `[propext, Classical.choice, Quot.sound]`; any other
axiom, `sorryAx`, or `native_decide` is a rejected close.

---

## 7. Risks and the statement/proof dialectic

These are the points where the planner expects a statement wall (not merely a
proof-strategy wall) and the record will be revised rather than the proof forced:

1. **`Val.ofIntAt?_ty` (Z0-V1).** The expected one-line `by cases t <;>
   simp_all [...]` closes it; if it does not, the planner drops the item rather
   than splitting it, because the value-typing fact is internal to the
   evaluator.
2. **Layout-table assumption.** `Program.layout` is an explicit ABI assumption,
   not a proved layout algorithm. A wrong entry makes `@sizeOf`/`@offsetOf` a
   false assumption; Z3/Z7 must carry the table as a premise and a later item
   may replace it with a verified layout computation. This is not a gap in the
   transition semantics.
3. **Defers on faults.** Z0 fixes `errdefer` to Zig-error exits only and
   `defer` to every exit. If Z3/Z7 needs a different reading of a panic/fault
   path, that is a statement revision to the semantics, not a local proof fix.
4. **Local aggregate lifetime.** Modelling stack arrays as heap allocations
   dropped at block exit is a conservative choice; if a Z3/Z7 refinement needs
   to observe a `Buffer`'s inline storage after its declaring frame, the Z5/Z7
   contract must state the lifetime instead of assuming Z0's model.

The removal of `EvalRel`/`ExecRel`, the soundness/determinism/fuel items, and
`Z0-M1`/`Z0-M4`/`Z0-M5` is the planner's response to the Z0 minimality
requirement, not a weakening of the semantics: every feature listed in §1 still
has a transition rule; determinism is by construction of the fuel-indexed
functions; aggregate layout is an explicit assumption rather than a fabricated
algorithm.

The planner does not claim any of these closed. Each item's `Evidence` stays
`pending` until a remote kernel check plus the per-item review accept it, and
the review compares the recorded signature byte-for-byte with the worktree/module source.

---

## 8. What this record does not claim

- It does not claim the shipped parser, sink, DOM, builder, encoder, or any
  `python/src/*.zig` function refines a `SourceModel`. `Refines` is a
  placeholder relation; Z3/Z7 own the refinements.
- It does not claim Zig compiler correctness, CPython ABI correctness, or
  allocator/libc semantics; those remain the DAG's X3–X5 external items and the
  `ExternOracle` assumption.
- It does not claim the `Program.layout` entries match the target ABI; they are
  explicit assumptions for Z3/Z7.
- It does not add a C/yyjson path and does not modify `python/`.
- It does not edit `Zigolean/Core`, `Zigolean/Semantics/Exec`,
  `Zigolean/Surface`, or the lakefile.
- It does not stage or commit anything. The lead compiles the scaffold remotely
  after this record is reviewed.

## 9. As-built status (supersedes the pending evidence of §5)

This section records what was actually built and checked. It is the state the
review compares against; the declaration sketches in §4 are informative where
they differ from the list below.

### Modules and remote check

All modules are new and under `Zigolean/Theory/ZigSubset/`; no existing module
was edited. Built on the Z0 worker with

```text
lake --packages=/tmp/z0pkgs.json build
```

This is the default whole-project kernel check on the settled tree; its exact
target line, exit, and olean-freshness check are in the final report. The
earlier subset-only builds are not evidence for the final bytes. The axiom
census from `Witness.lean` is:

```text
Val.ofIntAt?_ty                     [propext]
Ptr.write?_const                    [propext, Quot.sound]
Slice.subslice?_sound               [propext]
Program.wf_comptime                 [propext]
Program.wf_bodies                   [propext]
```

Every entry is within `{propext, Classical.choice, Quot.sound}`; there is no
`sorryAx`, no `native_decide`, and no new axiom.

### Closed ledger items

| ID | Declaration | Module | Evidence |
|---|---|---|---|
| Z0-C1 | `Program.run` | `Contract.lean` | definition, compiled |
| Z0-C2 | `Program.Denotes` | `Contract.lean` | definition, compiled |
| Z0-I1 | `Refines` | `Contract.lean` | definition (interface), compiled |
| Z0-I2 | `ExternOracle` | `Semantics.lean` | definition (interface), compiled |
| Z0-S1 | `Program.wf_comptime` | `Contract.lean` | proof, `[propext]` |
| Z0-S2 | `Program.wf_bodies` | `Contract.lean` | proof, `[propext]` |
| Z0-V1 | `Val.ofIntAt?_ty` | `Values.lean` | proof, `[propext]` |
| Z0-M2 | `Ptr.write?_const` | `Memory.lean` | proof, `[propext, Quot.sound]` |
| Z0-M3 | `Slice.subslice?_sound` | `Memory.lean` | proof, `[propext]` |

### Open items (not claimed closed)

`Z0-X1`/`Z0-X2` (`addOrZero`'s concrete runs), `Z0-X3`–`Z0-X5`
(`subChecked`/`subOr`; **not defined** in `Example.lean`), `Z0-R1` (the
`Refines` realization), and `Z0-W1` are **open**. `Z0-W1` is **partial/blocked**
on `Z0-X1`, `Z0-X2`, `Z0-X4`, and `Z0-X5`: the cheap witness `example`s and
the axiom census for the closed lemmas are in `Witness.lean`, but they do not
close the bundle.
Only `addOrZero` is defined in `Example.lean`; its concrete run theorem is not
proved. The reason is measured, not a semantic gap: `runTask`
is a fuel-indexed well-founded recursion, and the current kernel does not
reduce a concrete fuel numeral through it; `native_decide` would, but this
repository forbids it. Consequently the `Program.wf` admission checks for the
examples are also not closed by `decide`. Z3/Z7 own the example runs and the
shipped refinement; the statements remain in `Example.lean`'s open-obligation
section.

### Final module set and compile result

The final Lean module set is `Syntax.lean`, `Values.lean`, `Memory.lean`,
`Semantics.lean`, `Contract.lean`, `Example.lean`, `Witness.lean`, and
`Basic.lean`, all under `Zigolean/Theory/ZigSubset/`. `Example.lean` defines
only `addOrZero`; `subChecked`/`subOr` are prose only. The doc beside this
section is the only non-Lean file. The final evidence is the default
whole-project `lake build` on the settled tree; its exact target line, exit,
olean freshness check, and source hashes are in the final report.

### Declaration deviations from §4 (statement revisions)

1. Function and error identity is `Nat`, not `String`: `Func.id`,
   `ExternDecl.id`, `Program.entry`, `Expr.call`, `Expr.callExtern`,
   `Val.fnPtr`, `ErrorSet := List Nat`, `Expr.errLit`, `Val.err`,
   `Pat.errorName`, `Outcome.errored`, and the oracle/error results. Name
   resolution is an elaboration-time obligation; the core is identified by
   `Nat`, which also makes the decidable checker reducible. This is why the
   core has no string decision procedure.
2. `Val` carries the type information needed for a total `Val.ty?`: `opt` and
   `array` carry their payload/element `Ty`, `err`/`ok`/`enum`/`strct`/`fnPtr`
   carry their full `Ty`. `Val.slice`/`manyPtr`/`singlePtr` carry the logical
   element `Ty` beside the byte-oriented model descriptor.
3. `SourceModel` is `{ admits : List Val → Prop,
   beh : List Val → Val → Heap → Prop, refusals : List Val → Nat → Heap → Prop }`.
   `Program.Denotes`/`DenotesError` expose the final heap from `runRaw`, and
   `Refines` requires every admitted input to return a permitted value or a
   permitted Zig error with a permitted final heap. This lets Z3/Z7 compare
   parser input bytes and encoder output bytes; the heap-free `Outcome` remains
   only a convenience observation. No aggregate decision procedure is needed.
4. `Program.wf` checks `Stmt.wf` with a fixed fuel `4096`; `Expr.wf`/`Stmt.wf`
   are fuel-indexed to avoid a termination obligation through `List`-nested
   subexpressions. Aggregate layout remains a `LayoutTable` fact.
5. The memory helpers are `SliceOps.readElem?/writeElem?` and
   `PtrOps.readVal?/writeVal?/readElem?/readVec?/readVecU8Aux/add?/sub?/toSlice?/cstring?`,
   keeping the model's `Slice`/`Ptr` namespaces unmodified.

### Build/check caveat

The remote build used a `--packages` override that points at the worker's
prebuilt package cache at the exact pinned revisions; it did not resolve a
dependency from the network and did not modify the repository's lake manifest.

### Checker scope

`Ty.wf` checks scalar widths, pointer/slice/optional recursion, error-union
payloads, arrays, and enum backing types. It does not recursively check the
field types of a `strct` or the parameter/result types of a `fnPtr`; those are
checked where the aggregate is used (`structLit`, `field`, a call), not
globally. This is the static checker's declared scope, not a claim that it
reimplements Zig's checker. `Expr.wf` and `Stmt.wf` are fuel-indexed
conservative checkers: a program they reject may still be valid Zig, and the
elaborator remains trusted for the parts the core does not re-check.

### Final whole-project check result

The default whole-project command

```text
lake --packages=/tmp/z0pkgs.json build
```

completed with `BUILD_EXIT=0` and the line
`Build completed successfully (390 jobs).` The subset oleans are newer than
their final sources:

```text
Contract.olean  2026-12-13 00:02:08Z  > Contract.lean  00:01:38Z
Example.olean   2026-12-13 00:06:52Z  > Example.lean   00:06:18Z
Witness.olean   2026-12-13 00:06:52Z  > Witness.lean   23:58:53Z
Basic.olean     2026-12-13 00:06:52Z  > Basic.lean     23:28:18Z
Syntax.olean    2026-12-12 23:51:07Z  > Syntax.lean    23:50:35Z
Values.olean    2026-12-12 23:52:21Z  > Values.lean    23:51:50Z
Memory.olean    2026-12-12 23:52:21Z  > Memory.lean    23:43:47Z
Semantics.olean 2026-12-12 23:52:23Z  > Semantics.lean 23:51:14Z
```

The final source hashes are in the run report. No commit was made.

### Known limitations

The final scaffold has these limitations:

1. **Refusal channel.** `RunRes.err` is not constructed by the built `call`:
   an error-union return (`returned (.err …)` or `errored e`) becomes
   `.ok (.err f.ret …)`. `Program.run` never reaches its `.errored` branch, so
   `DenotesError` and the refusal disjunct of `Refines` are vacuous, and
   `Z0-X3`'s `Outcome.errored` statement is not provable under the built code.
   This is a statement wall: implement the documented `RunRes.err` mapping and
   make `Program.run` observe a returned error, or narrow the interface to
   returned error values and record the revision.
2. **Runtime `for` is not implemented.** The core has `while` and `inlineFor`
   only; the prose claim that a runtime slice/range `for` is modelled is
   narrowed to: runtime `for` is outside the built subset.
3. **Aggregate memory is not implemented.** `Memory.readVal?` refuses every
   `strct` element, and `addrOf` faults for aggregate locals; the prose claim
   that aggregate elements/locals are layout-assembled is narrowed to:
   aggregate in-memory layout and `&localAggregate` are outside the built
   subset; `LayoutTable` remains the extern-ABI fact.
4. **Only `addOrZero` is defined**; `subChecked`/`subOr` and the `Refines`
   realization are prose/open.
5. **Short-circuit `and`/`or` are strict** in the built semantics (both
   operands are evaluated), so a fast-path guard that relies on laziness can
   fault; `inlineFor` restores the whole environment rather than dropping only
   its binding; variadic extern calls fail the arity check; `@memcpy` and
   `comptimeConst` fault `.unsupported`/`.unmodeledComptime`. These are
   recorded limitations, not modelled features.
6. **Dead helpers / reachability.** `PtrOps.sub?/toSlice?/cstring?`,
   `ErrorSet.union`, and the example value abbreviations have no program-level
   caller; pointer subtraction, error-set union and the remaining helpers are
   therefore present as definitions but not reachable from the built syntax.
   Pointer addition (`PtrOps.add?`) and vector dereference loads
   (`PtrOps.readElem?`/`readVec?`) are reachable. The record's §1/§3/§4
   feature claims are read subject to this section.

The whole-project build evidence still holds for the Lean bytes; these are
record/feature-scope findings, not a build failure.
