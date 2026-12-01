# Zig surface specification

## 1. Scope and status

This document is the normative statement of the admitted Zig surface for this project. It
records the source language the project accepts: the lexical grammar, the type and expression
forms, the statement forms, the elaboration and coercion rules, the definedness conditions,
and the rejection list. It is not a tutorial, and it is not a Zig-language document. Where it
and the Zig language reference differ, this document defines what this project accepts.
Admission is a claim about the grammar and the typing rules stated here; it is not a claim
that stock Zig accepts every admitted unit. This document models none of the reference
compiler's other diagnostics: stock Zig also rejects an unused parameter, an unused local
`var` or `const`, a local `var` that is never mutated, and a statement following a terminating
statement as unreachable code, and none of those is modeled here, so an admitted unit may still
be rejected by the reference compiler for one of them. The reference comparison (Z7) compiles
admitted fixtures at the pinned release, so a fixture must read every binding it declares,
mutate every `var` it declares (by assigning it or by storing through it; a binding that is
only read is declared `const`), and place no statement after a statement that terminates in
the sense of section 5.

The pin is Zig 0.17.1 on x86-64 with 64-bit `usize`. Section 2 records the commands that
established it.

At this revision Z3 (`Zigolean/Surface`) supplies the span-carrying surface AST, lexer and
parser, and Z4 (`Zigolean/Elab`) supplies `elaborate : Surface -> Except ElabError Core` for
scalar units and `Zigolean.Elab.Node.elaborateNode : Surface -> Except NodeError NodeModule`
for the admitted record unit. Both modules exist and implement this document. The record unit
is exactly one fixed-layout declaration, `const Node = extern struct { payload: u32, next:
?*Node };`, followed by one function over the closed node types `bool`, `u32`, `*Node` and
`?*Node`; it is the only form in which a pointer or an optional type is admitted. The parser
and elaborators remain trusted, not verified: the Z7 fixture comparison against the pinned
compiler and the source theorem (Z8), which is stated on the elaborated core rather than on
the surface text, do not exist. Nothing in this document asserts that any Z7 or Z8 machinery
exists.

A byte source span must survive parsing and elaboration, because the same span carries Z8's
proof obligations: arithmetic and slice obligations are generated at the corresponding
source spans. Every rejection in section 10 reports the offending byte span for the same
reason.

## 2. Pinned inputs

Every command in this section was executed at this worktree on 2026-12-01. The
`nix develop --offline -c ...` commands were executed inside the pinned dev shell, and the
`nix eval --offline ...` commands were evaluated offline from the flake; every listed command
exited 0. The recorded output is what each command printed, with the two `zig env` fields
de-indented as noted below.

| Pin | Value | Source of truth | Command | Observed output | Guard |
| --- | --- | --- | --- | --- | --- |
| Zig release | `0.17.1` | `flake.nix` (`pins.zigVersion`, the version of the locked nixpkgs) | `nix eval --offline --raw .#pins.zigVersion` | `0.17.1` | `tools/checks/z1-devshell.sh` |
| Zig release in the dev shell | `0.17.1` | the `zig` executable the dev shell exposes | `nix develop --offline -c zig version` | `0.17.1` | `tools/checks/z1-devshell.sh` |
| Target | native triple `x86_64-linux-gnu`; native target string `x86_64-linux.7.0...7.0-gnu.2.44`; pointer width 64; index width 64 | `nix develop --offline -c zig env` | `nix develop --offline -c zig env` | `.version = "0.17.1",` and `.target = "x86_64-linux.7.0...7.0-gnu.2.44",` (the two fields below, with the printer's indentation removed, otherwise byte-for-byte) | none |
| `usize` width | 64 bits | comptime probe compiled by the pinned compiler (block below) | `nix develop --offline -c zig build-exe ...` | no output; exit 0 | none |
| nixpkgs revision | `e713fda5ec9fad59317d86214b1ee646a11896ea` | `flake.lock:145` | none: the value is read from the lock | `"rev": "e713fda5ec9fad59317d86214b1ee646a11896ea"` | indirect: `tools/checks/z1-devshell.sh` evaluates the same flake pins |
| Lean toolchain (context) | `leanprover/lean4:v4.35.0` | `lean-toolchain` | `nix eval --offline --raw .#pins.leanVersion` | `4.35.0` | `tools/checks/z1-devshell.sh` |
| Lean-LLVM (context) | `dcfcb07491d200cde9179b59e044a0f49a3db722` | `lakefile.toml`, `lake-manifest.json` | none: context for the project, not a property of the surface | n/a | `tools/checks/z1-devshell.sh` asserts `pins.leanllvmRev` |

`zig env` prints a large structure whose remaining fields are host-specific, so only the two
fields this document relies on are reproduced with the printer's indentation removed and
otherwise byte-for-byte:

```text
.version = "0.17.1",
.target = "x86_64-linux.7.0...7.0-gnu.2.44",
```

The canonical triple is `x86_64-linux-gnu`, the pointer width is 64, and the index width is
64. The LLVM data-layout string and the pointer attributes are Z9's emission concern and are
not pinned here.

`usize` is 64 bits at this target. The evidence is a comptime probe compiled by the pinned
compiler; the probe is outside the admitted grammar of sections 3 to 7, and exists only to
observe the width. It creates its input in the same block:

```bash
tmp=$(mktemp -d)
cat > "$tmp/usize_width.zig" <<'EOF'
comptime {
    if (@bitSizeOf(usize) != 64) @compileError("usize is not 64 bits");
}
pub fn main() void {}
EOF
nix develop --offline -c zig build-exe "$tmp/usize_width.zig" -femit-bin="$tmp/usize_width"
```

Executed on 2026-12-01: exit status 0, no output. The build fails if `usize` is not 64 bits.

### 2a. Verification and its limits

**Coverage.** The Zig release and the Lean toolchain claims are guarded mechanically by the
committed check `tools/checks/z1-devshell.sh`, which asserts that `.#pins.zigVersion` is
`0.17.1`, that the dev shell's `zig version` reports `0.17.1`, and that `lean --version`
reports `4.35.0` (with `lean-toolchain` naming `leanprover/lean4:v4.35.0`). AGENTS.md requires
that check to be re-run after each later work item. The target triple and the 64-bit width of
`usize` are not asserted by any committed check today: they are established by executing
the commands above and by inspection, and they become observable in a compiled program at Z7,
when admitted fixtures are compiled at the pinned release and target. Those fixtures are
subject to section 1's fixture constraint (every binding read, every `var` mutated, no
statement after a terminating one), because the reference compiler's
unused-binding, never-mutated and unreachable-code diagnostics are not modeled here.

**Consumers.** Each row family is executed at build time by the consumer named here, and the
six committed `#guard` modules are the checks that run it. `lake build` compiles them because
the library's globs are `Zigolean` and `Zigolean.*`.

| Row family | Consumer | Executing checks |
| --- | --- | --- |
| Lexical grammar of section 3, including the closed reserved set and the two admitted `@` tokens; the scalar type, function, expression and statement grammar of sections 4 to 7; parser-phase rejections R1-R6, R8-R11 and R14; the parser half of R7; the parser half of W6; and reserved-word rejection | `Zigolean.Surface.parse` (`Zigolean/Surface/Parser.lean`, `Zigolean/Surface/Lexer.lean`) | `#guard` scenarios in `Zigolean/Surface/Contract.lean` and `Zigolean/Surface/Tests.lean` |
| Typing rows E1-E10 including E5b; statement rows S1-S11; coercions C1-C11 and X1-X8; elaborator-phase rejections R12-R13, the elaborator half of R7, W1-W5 and the elaborator half of W6; the body-termination rule of section 5 | `Zigolean.Elab.elaborate` (`Zigolean/Elab/Basic.lean`) | `#guard` scenarios in `Zigolean/Elab/Tests.lean` |
| Record-unit grammar of sections 4a, 5, 6a, 7 and 10: the record declaration, the node types, field, unwrap and `null` forms, the field store, and the parser-phase record rejections | `Zigolean.Surface.parse` node mode (`Zigolean/Surface/Parser.lean`, `Zigolean/Surface/Lexer.lean`) | `#guard` scenarios in `Zigolean/Surface/NodeContract.lean` and `Zigolean/Surface/NodeTests.lean` |
| Node typing rows N1-N12; statement form S12; coercion C12 and rejections X9-X10; the record-shape, node-error and body-termination rules; the closed scalar rejection of a record unit | `Zigolean.Elab.Node.elaborateNode` (`Zigolean/Elab/Node.lean`) | `#guard` scenarios in `Zigolean/Elab/NodeTests.lean` |
| Record layout facts of section 4b | `Zigolean.Surface.Record` (`Zigolean/Surface/Record.lean`) | `#print axioms` in that module, compiled by `lake build` |

The mapping is the claim: the `#guard` scenarios execute the consumers and pin the decided forms
and rejections, but they are not an exhaustive scenario per row, and no count of rows is implied.

**Limit.** The grammar, the coercion table and the rejection list are no longer prose only: the
`#guard` scenarios in `Zigolean/Surface/Contract.lean`, `Zigolean/Surface/Tests.lean`,
`Zigolean/Surface/NodeContract.lean`, `Zigolean/Surface/NodeTests.lean`,
`Zigolean/Elab/Tests.lean` and `Zigolean/Elab/NodeTests.lean` execute them, and `lake build`
compiles those modules under the `Zigolean.*` glob. No file under `tools/` asserts them;
`tools/checks/z1-devshell.sh` asserts the pins (the Zig release, the Lean toolchain, and the
Lean-LLVM revision) and runs the build. The parser and elaborators are trusted, not verified;
the Z7 fixture comparison and the Z8 theorem do not exist; and neither the target triple nor
the 64-bit `usize` width is asserted by any committed check. A disagreement is still resolved by
amending this document and its consumer in the same change, with this document normative.

## 3. Lexical grammar

Source is UTF-8, but the admitted alphabet is ASCII. Whitespace (space, tab, CR, LF) separates
tokens. `//` to the end of the line is a comment, and `///` has no doc-comment semantics: it is
the same comment. There are no block comments in the admitted surface; `/* */` is not admitted
and is rejected.

```text
digit      = "0" ... "9"
int_lit    = digit { digit }
ident      = ( letter | "_" ) { letter | digit | "_" }
letter     = "a" ... "z" | "A" ... "Z"
```

Reserved words may not be used as identifiers. The reserved set is closed:
- Zig keyword spellings: addrspace, align, allowzero, and, anyframe, anytype, asm, break,
  callconv, catch, comptime, const, continue, defer, else, enum, errdefer, error, export,
  extern, fn, for, if, inline, linksection, noalias, noinline, nosuspend, opaque, or, orelse,
  packed, pub, resume, return, struct, suspend, switch, test, threadlocal, try, union,
  unreachable, var, volatile, while.
- Former keyword spellings reserved for compatibility: async, await, usingnamespace. Zig 0.17
  no longer treats them as keywords, but this surface reserves them, which narrows the admitted
  set without admitting any spelling the reference compiler rejects.
- Literal words: true, false, null, undefined.
- The admitted type names that are word spellings: bool, u8, u32, u64, usize. (The two slice
  spellings are not identifiers.)
- Other primitive-type spellings, and width-suffixed spellings reserved for compatibility:
  type, void, noreturn, anyopaque, anyerror, comptime_int, comptime_float, isize, c_char,
  c_short, c_ushort, c_int, c_uint, c_long, c_ulong, c_longlong, c_ulonglong, c_longdouble,
  and every word matching `i<digits>`, `u<digits>` or `f<digits>`.

  The `i<digits>` and `u<digits>` spellings are primitive integer type names; the `f<digits>`
  shape is reserved for compatibility even though only `f16`, `f32`, `f64`, `f80` and `f128` are
  primitive, so a word such as `f99` is rejected here although stock Zig would admit it as an
  identifier. Reserving it is a deliberate narrowing.
- The single underscore `_`.

The five word-spelling type names `bool`, `u8`, `u32`, `u64` and `usize` are reserved
identifiers, and only the type production of section 4 admits them, in type position.

An identifier is an ident token that is not a reserved word. The parser enforces the closed
reserved set at every identifier position — binding, parameter, function name, assignment
target, expression start, and the start of a top-level declaration — rejecting the offending
token at its own span, including a word matching the `i<digits>`, `u<digits>` or `f<digits>`
shape. Reserving a word can only narrow the admitted surface, so it never admits a spelling
the reference compiler rejects; if a later item finds a stock-Zig special spelling missing
from this list, adding it is a narrowing change.

Integer literals are decimal only: no `_` digit separators, no `0x`, `0o` or `0b` prefix, no
leading `+`, and a leading `-` is not part of a literal. There are no string or character
literals and no float literals. `undefined` is rejected everywhere. In a scalar unit `null` is
rejected; in a record unit `null` is the admitted null-pointer literal of section 6a.

`@as` and `@intCast` are the only admitted `@` tokens. Any other `@`-prefixed token is rejected
by the parser at that token's span. `?` is a token only in a record unit, where it prefixes the
type `?*Node` and forms the unwrap postfix `.?`; in a scalar unit the parser rejects it with
`unsupportedOperator "?"` at its own span. The record declaration spells `extern` and `struct`
as identifier text, not as general keywords, and `Node`, `payload` and `next` are ordinary
identifiers outside their record positions.

## 4. Types

| ID | Spelling | Description | Role notes |
| --- | --- | --- | --- |
| T1 | `bool` | boolean | condition type; equality only, no ordering |
| T2 | `u8` | unsigned 8-bit integer | byte value type; load result and store value |
| T3 | `u32` | unsigned 32-bit integer | scalar value |
| T4 | `u64` | unsigned 64-bit integer | scalar value |
| T5 | `usize` | unsigned pointer-width integer, 64 bits at the pinned target | length, index and endpoint type |
| T6 | `[]const u8` | read-only byte-slice view: allocation identity, offset, length, read-only mode | loads, `.len` and subslicing; no stores |
| T7 | `[]u8` | writable byte-slice view: allocation identity, offset, length, writable mode | loads, stores, `.len` and subslicing |
| T8 | `*Node` | non-null pointer to the record | record unit only: field receiver, unwrap result, comparison, return |
| T9 | `?*Node` | optional pointer to the record, address 0 encoding null | record unit only: the `next` field, `null`, declarations, assignment, comparison |

```text
Type      = "bool" | "u8" | "u32" | "u64" | "usize" | "[]const u8" | "[]u8"
```

The five word-spelling type names are reserved identifiers (section 3), so no binding,
parameter, or function may share a type's spelling. The parser rejects such a spelling at
every identifier position, the function name included. For a directly constructed module
that bypasses the parser, the elaborator rejects a reserved spelling as a binding name and as
a parameter name with `reservedBinding`; it does not check the function name, which it uses
only for diagnostics (section 5).

`usize` is distinct from `u64` even where both are 64 bits wide, and the two do not unify by
width. The slice descriptors are views, not ownership. Both slice types can refer to the same
caller-provided bytes, and a store through a `[]u8` view is visible through any view over the
same bytes. `[]const u8` limits writes through that view only; it does not require the
underlying bytes to be immutable. In a scalar unit there is no pointer type, no array type, no
optional, no error union, no signed type, no float, and no `void`. A record unit admits exactly
the two node pointer types T8 and T9, and no other pointer or optional form.

### 4a. Record-unit types

A record unit's type production is closed to the four node types; `bool` and `u32` are T1 and
T3, and `*Node` and `?*Node` are T8 and T9:

```text
TypeNode  = "bool" | "u32" | "*Node" | "?*Node"
```

No `u8`, `u64`, `usize`, slice, array, or any other pointer or optional form is admitted in a
record unit. The node core carries the corresponding closed type `NodeTy` with constructors
`bool`, `u32`, `ptr` and `optPtr`.

### 4b. Record layout at the pinned target

The record declaration is `const Node = extern struct { payload: u32, next: ?*Node };`.
`extern struct` uses the target C ABI, the System V AMD64 ABI's data layout for C structures,
so fields keep declaration order and the layout is the C layout of the equivalent structure.
A plain `struct` is free to reorder fields; the measured plain structure placed `next` at
offset 0 and `payload` at offset 8, which is why the admitted declaration is `extern struct`.

| Item | Value | Justification |
| --- | --- | --- |
| `payload` size / align | 4 / 4 | `u32` scalar |
| `payload` offset | 0 | first field, already 4-aligned |
| padding | bytes 4–7 | `next` requires 8-alignment |
| `next` size / align | 8 / 8 | optional pointer is pointer-sized |
| `next` offset | 8 | next multiple of 8 |
| record size | 16 | `8 + 8`, rounded up to the maximum alignment |
| record align | 8 | `max(4, 8)` |
| `*Node` size / align | 8 / 8 | C pointer |
| `?*Node` size / align | 8 / 8 | optional pointer keeps the pointer layout |
| null encoding | address 0, all-zero bits | measured `@intFromPtr(@as(?*Node, null)) = 0` |

The facts are definitions with computation-checked proofs in `Zigolean.Surface.Record`:
`payloadOffset`, `payloadSize`, `payloadAlign`, `nextOffset`, `nextSize`, `nextAlign`, `size`,
`align`, `ptrSize`, `ptrAlign` and `nullAddress`. The relations `nextOffset = payloadOffset +
payloadSize + 4`, `size = nextOffset + nextSize`, `size % align = 0`, the offset alignments and
`ptrSize = nextSize` are proved by `rfl` or `decide`, and `#print axioms` reports no axiom.

The probe is outside the admitted grammar and exists only to observe the layout. It creates its
input in the same block and was executed on 2026-12-01:

```bash
tmp=$(mktemp -d)
cat > "$tmp/node_layout.zig" <<'EOF'
const Node = extern struct { payload: u32, next: ?*Node };
comptime {
    if (@offsetOf(Node, "payload") != 0) @compileError("payload offset");
    if (@offsetOf(Node, "next") != 8) @compileError("next offset");
    if (@sizeOf(Node) != 16) @compileError("Node size");
    if (@alignOf(Node) != 8) @compileError("Node align");
    if (@sizeOf(*Node) != 8) @compileError("pointer size");
    if (@alignOf(*Node) != 8) @compileError("pointer align");
    if (@sizeOf(?*Node) != 8) @compileError("optional pointer size");
    if (@alignOf(?*Node) != 8) @compileError("optional pointer align");
    if (@intFromPtr(@as(?*Node, null)) != 0) @compileError("null encoding");
}
pub fn main() void {}
EOF
nix develop --offline -c zig build-exe "$tmp/node_layout.zig" -femit-bin="$tmp/node_layout"
```

Observed: exit status 0, no compiler output (the dev shell prints only its Git-tree dirty
warning). The plain-`struct` measurement used the same compiler and target:

```bash
tmp=$(mktemp -d)
cat > "$tmp/plain_layout.zig" <<'EOF'
const std = @import("std");
const Node = struct { payload: u32, next: ?*Node };
pub fn main() void {
    std.debug.print("payload={d} next={d} size={d} align={d}\n", .{
        @offsetOf(Node, "payload"), @offsetOf(Node, "next"),
        @sizeOf(Node), @alignOf(Node) });
}
EOF
nix develop --offline -c zig build-exe "$tmp/plain_layout.zig" -femit-bin="$tmp/plain_layout"
"$tmp/plain_layout"
```

Observed: `payload=8 next=0 size=16 align=8`.

## 5. Compilation unit and function form

```text
Unit       = Function | RecordUnit
RecordUnit = RecordDecl Function
RecordDecl = "const" "Node" "=" "extern" "struct" "{" "payload" ":" "u32" ","
             "next" ":" "?*Node" "}" ";"
Function  = "fn" ident "(" [ Param { "," Param } ] ")" Type Block
Param     = ident ":" Type
Block     = "{" { Statement } "}"
```

A scalar unit is exactly one function. A record unit is exactly one record declaration followed
by exactly one function; no other top-level declaration is admitted. The record name is `Node`,
and its fields are `payload: u32` and `next: ?*Node`, in that order, separated by one comma and
with no trailing comma. A syntactic deviation from the record declaration is a parser
rejection; a wrong record name, field name, or admitted-but-wrong field type is a node
elaborator rejection with a span. The `Function` production of a record unit uses the node type
set of section 4a, so its result type is one of `bool`, `u32`, `*Node` or `?*Node`.

Calls are outside the grammar, so a second function would be unreachable and is rejected.
Every parameter and the result type are explicit; in a scalar unit the result type is required
and must be one of `bool`, `u8`, `u32`, `u64` or `usize`; `void` is not an admitted type.
Parameters are immutable bindings inside the body. There is no trailing comma after the last
parameter, and no `pub`, `export`, `inline`, `noinline`, `callconv`, `align`, attributes,
generic parameters, `comptime` parameters, varargs, or nested functions. The function name is
irrelevant to elaboration except for diagnostics; a reserved spelling as a function name is
rejected by the parser at the name's span.

A statement list terminates when it contains a `return`, a block that terminates, or an
`if`/`if-else` whose every branch terminates; a `while` never terminates. A function body must
terminate; otherwise it is rejected at elaboration with the span of the body's closing brace.
This is deliberately conservative: an infinite loop whose body always returns is rejected here
even where stock Zig accepts it.

## 6. Expressions

```text
Expr        = CompareExpr
CompareExpr = AddExpr [ CompareOp AddExpr ]
CompareOp   = "==" | "!=" | "<" | "<=" | ">" | ">="
AddExpr     = PostfixExpr { AddOp PostfixExpr }
AddOp       = "+" | "-" | "+%"
PostfixExpr = Primary { Postfix }
Postfix     = "[" Expr "]" | "[" Expr ".." Expr "]" | "." "len"
Primary     = int_lit | "true" | "false" | ident | "(" Expr ")"
            | "@as" "(" Type "," Expr ")"
            | "@intCast" "(" Expr ")"
```

| ID | Zig spelling | Grammar production | Result type | Operand requirements | Fault rule |
| --- | --- | --- | --- | --- | --- |
| E1 | integer literal, e.g. `255` | `int_lit` | the type required by context (C9) | a literal with no expected integer type is rejected: there is no default integer type and `comptime_int` is not an admitted type | none |
| E2 | `true`, `false` | `"true"` / `"false"` | `bool` | none | none |
| E3 | local reference, e.g. `x` | `ident` | declared or inferred type of the binding | the name must be a parameter or a previously declared `const`/`var` in scope | none |
| E4 | `( e )` | `"(" Expr ")"` | type of the inner expression | none | inherits the inner expression |
| E5 | `@as(T, e)` | `"@as" "(" Type "," Expr ")"` | `T` | the type of `e` must coerce to `T` by C1-C10; it adds no conversion beyond the table | inherits the inner expression |
| E5b | `@intCast(e)` | `"@intCast" "(" Expr ")"` | the expected type `T` supplied by the surrounding coercion site: an annotated declaration, an assignment right-hand side, a store value, a load or store index, a subslicing endpoint, `return`, or an `@as` target | a literal is elaborated directly at `T` under C9/X6; a non-literal must have a type whose pair with `T` is C1-C10; a non-literal with no expected type is rejected with `castNeedsExpected` at the `@intCast` span, so a non-literal in an arithmetic or comparison peer or in a condition is rejected there because those positions resolve or check after elaborating the operand | none |
| E6 | `a + b`, `a - b`, `a +% b` | `AddExpr { AddOp PostfixExpr }` | the resolved operand type | both operands must resolve to one admitted unsigned integer type (a literal takes the other operand's type, or one of C2-C6 applies to the narrower side); two non-literals of equal width but distinct types (`u64` and `usize`) are rejected as ambiguous | `+` requires F5; `-` requires F6; `+%` is total and wraps per F8 |
| E7 | `a == b`, `a != b`, `a < b`, `a <= b`, `a > b`, `a >= b` | `CompareExpr` with one `CompareOp` | `bool` | `==` and `!=` take both operands of one admitted type, including `bool` equality; `<`, `<=`, `>`, `>=` take one unsigned integer type only. Comparing slices is rejected. Operands are resolved by C1-C6 and C9; a mixed `u64`/`usize` comparison is rejected as ambiguous, like arithmetic | none |
| E8 | `s[i]` | `PostfixExpr "[" Expr "]"` | `u8` | `s` has type T6 or T7; the index must be usable as `usize` (C1, C4, C6, C7, C9) | F1 |
| E9 | `s.len` | `PostfixExpr "." "len"` | `usize` | `s` has type T6 or T7 | none (total) |
| E10 | `s[lo..hi]` | `PostfixExpr "[" Expr ".." Expr "]"` | the slice type of `s` (T6 gives T6, T7 gives T7) | `s` has type T6 or T7; both endpoints must be usable as `usize` | F3 and F4 |

Postfixes apply left to right, so `s[a..b][i]`, `s[0..k].len` and `s[a..b][c..d]` are admitted.
Each receiver must have type T6 or T7; a receiver that is not a slice is an elaborator rejection
at the receiver's span, so `x.len.len` is rejected at the inner `.len` because `usize` is not a
slice. The result of a subslicing is a view with the same allocation identity and slice type as
`s` (T6 gives T6, T7 gives T7), so stores through a `[]u8` result are visible through any view
over the same bytes. In a scalar unit, calls and fields other than `.len` remain parser
rejections; a record unit uses the node expression forms of section 6a instead.

`+`, `-` and `+%` share one precedence level and are left-associative, so `a - b + c` means
`(a - b) + c`. Comparison binds looser than addition, and at most one comparison appears per
expression, so `a < b < c` is a parse rejection. There are no unary operators.

### 6a. Record-unit expressions

A record unit keeps the precedence, postfix composition and primary shapes of section 6, and
replaces the type-specific forms with the closed node set. The postfixes are:

```text
NodePostfix = "." "payload" | "." "next" | "." "?"
```

The node primary and comparison forms are:

```text
NodePrimary = int_lit | "true" | "false" | "null" | ident | "(" NodeExpr ")"
            | "@as" "(" TypeNode "," NodeExpr ")" | "@intCast" "(" NodeExpr ")"
NodeExpr    = NodePrimary { NodePostfix } [ CompareOp NodePrimary { NodePostfix } ]
```

A primary with additive operators uses the same `AddExpr` shape as section 6; the operands must
be `u32` after a literal takes the other side's type. The admitted forms and their rules are:

| ID | Form | Result | Requirement | Rejection |
| --- | --- | --- | --- | --- |
| N1 | `n` (u32 literal) | `u32` at the expected type | expected type is `u32`; value ≤ 2^32−1 | `literalNeedsType`, `literalAtNonInteger`, `literalOutOfRange` |
| N2 | `true`, `false` | `bool` | expected type `bool` or none | `typeMismatch` |
| N3 | `null` | `?*Node` | the expected type is exactly `?*Node` | `nullNeedsPointer` |
| N4 | `p.payload` | `u32` | receiver type `*Node` | `fieldOnOptional` for `?*Node`, `fieldOnNonPointer` otherwise |
| N5 | `n.next` | `?*Node` | receiver type `*Node` | as N4 |
| N6 | `q.?` | `*Node` | receiver type `?*Node` | `unwrapNonOptional` |
| N7 | pointer `==`/`!=` | `bool` | pointer pairs; `*Node`/`?*Node` unify at `?*Node` with the non-null side coerced; either side may be `null` | `nullNeedsPointer` for `null == null`, else `typeMismatch` |
| N8 | pointer `<`, `<=`, `>`, `>=` | — | never on a pointer | `pointerOrdering (op)` |
| N9 | pointer `+`, `-`, `+%` | — | never on a pointer | `pointerArithmetic (op)` |
| N10 | `u32` comparison or arithmetic | `bool` / `u32` | both operands `u32`; a literal takes the other side's type | `typeMismatch` |
| N11 | `bool` `==`/`!=` | `bool` | both operands `bool` | `typeMismatch` |
| N12 | `.len`, indexing, subslice, `@as`, `@intCast` | — | not admitted in a record unit | `unsupportedExpression (form)` |

Postfixes compose left to right, so `q.?.payload` is admitted: it unwraps `q` to `*Node` and
reads `payload`. `null` is typed only at `?*Node`; a pointer is never coerced to or from `u32`
or `bool`, and `u32` never widens, narrows, or mixes with `bool` inside a record unit. The
coercions are those of section 9 plus C12 and X9.

## 7. Statements

```text
Statement = ConstDecl | VarDecl | Assign | Store | Block
          | If | While | Return
ConstDecl = "const" ident [ ":" Type ] "=" Expr ";"
VarDecl   = "var" ident [ ":" Type ] "=" Expr ";"
Assign    = ident "=" Expr ";"
Store     = ident "[" Expr "]" "=" Expr ";"
StoreNode = ident "." ( "payload" | "next" ) "=" Expr ";"
If        = "if" "(" Expr ")" Statement [ "else" ( If | Statement ) ]
While     = "while" "(" Expr ")" Statement
Return    = "return" Expr ";"
```

A record unit replaces `Store` with `StoreNode`: a byte store and any field name other than
`payload` or `next` are not admitted there.

| ID | Zig spelling | Grammar production | Result type / effect | Operand requirements | Fault rule |
| --- | --- | --- | --- | --- | --- |
| S1 | `const name = expr;` | `"const" ident "=" Expr ";"` | declares an immutable local | the initializer must already have an admitted type after coercion; a bare integer literal cannot infer one (E1) and is rejected | none |
| S2 | `const name: Type = expr;` | `"const" ident ":" Type "=" Expr ";"` | declares an immutable local of `Type` | the initializer must coerce to `Type` (section 9) | none |
| S3 | `var name = expr;` | `"var" ident "=" Expr ";"` | declares an assignable local | same inference as S1: the initializer must already have an admitted type | none |
| S4 | `var name: Type = expr;` | `"var" ident ":" Type "=" Expr ";"` | declares an assignable local of `Type` | the initializer must coerce to `Type` | none |
| S5 | `name = expr;` | `ident "=" Expr ";"` | assignment to an existing local | `name` must be a `var` binding, not a parameter and not a `const`; the value must coerce to the binding's type; no compound assignment | none |
| S6 | `s[i] = expr;` | `ident "[" Expr "]" "=" Expr ";"` | byte store; initializes that byte | the target is a plain local identifier of type T7 subscripted once; the index must be usable as `usize`; the value must coerce to `u8`. A chained store such as `y[0..1][0] = v;` parses as a store whose base is the subslice expression, and the elaborator rejects any base that is not a plain local identifier with `nonStoreTarget` at the target span | F2 |
| S7 | `{ ... }` | `"{" { Statement } "}"` | introduces a scope; a statement, never a value | declarations are in scope from their statement to the end of the enclosing block; use before declaration is rejected; an empty block is admitted | none |
| S8 | `if (expr) stmt` | `If` without `else` | conditional statement | the condition's type must be exactly `bool`; no truthiness and no integer-to-bool coercion | none |
| S9 | `if (expr) stmt else stmt` | `If` with `else` | conditional statement | the same condition rule; `else` followed by another `if` forms an else-if chain; `else` is otherwise followed by a statement, normally a block | none |
| S10 | `while (expr) stmt` | `"while" "(" Expr ")" Statement` | loop statement | the condition's type must be exactly `bool`; the body is any admitted statement, normally a block; no continue expression, no `else`, no labels, no `break`, no `continue` | none |
| S11 | `return expr;` | `"return" Expr ";"` | returns from the function | the value must coerce to the function's declared result type; a bare `return;` is rejected because the result type is required and `void` is not admitted | none |
| S12 | `p.payload = e;`, `p.next = e;` | `ident "." ( "payload" \| "next" ) "=" Expr ";"` | field store; initializes that field | the base must have type `*Node`; the value must coerce to the field type (`u32` for `payload`, `?*Node` for `next`); a `const` pointer binding may store through its pointee; a store through `?*Node` is rejected with `fieldStoreBaseOptional` and a non-pointer base with `fieldStoreBaseNotPointer` | none |

Elaboration rules that are not per-form: name resolution is to locals only, with no globals, no
shadowing of an outer binding, and no duplicate declaration in one scope. Mutability is
recorded at elaboration from `const`, `var`, or parameter position; parameters are immutable.
Expected types propagate from the annotated declaration, the assignment right-hand side, the
store value, the load and store index, the subslicing endpoints, the `@as` target, and the
`return` position. A condition is exactly a `bool` check, and an arithmetic or comparison
peer supplies a type only to a literal operand: neither passes an expected type into a
non-literal operand, which is why a non-literal `@intCast` in one of those positions is a
`castNeedsExpected` rejection (E5b).

## 8. Definedness and faults

This table is the semantic contract that Z5 and Z6 implement. It is not a rejection list: a
well-typed program may fault.

| ID | Operation | Precondition | Fault |
| --- | --- | --- | --- |
| F1 | byte load at `i` | `i < s.len` | bounds fault |
| F2 | byte store at `i` | `i < s.len` | bounds fault |
| F3 | subslicing `s[lo..hi]` | `hi <= s.len` | bounds fault |
| F4 | subslicing `s[lo..hi]` | `lo <= hi` | bounds fault |
| F5 | ordinary `+` | the mathematical sum fits the operand width | arithmetic fault |
| F6 | ordinary `-` | the left operand is at least the right operand | arithmetic fault |
| F7 | byte read | that byte is initialized | uninitialized-read fault |
| F8 | wrapping `+%` | none | none: total, yielding `(a + b) mod 2^w` for width `w` |

Indexing or storing at index 0 on a zero-length slice is F1 or F2, not a special case: there is
no dereference of an empty slice. A fault is defined semantics for an out-of-domain input, not
a rejection. The admitted surface cannot itself create uninitialized bytes, because every local
requires an initializer and every store initializes its byte; F7 is therefore a precondition on
caller-provided buffers, stated for completeness of the model. Ordinary arithmetic is admitted
only where the proof shows no overflow, which is why its fault is modeled rather than removed.

## 9. Coercions

### 9a. Admitted coercions

| ID | From | To | Precondition | Sites |
| --- | --- | --- | --- | --- |
| C1 | any admitted type | the same type | always | every coercion site |
| C2 | `u8` | `u32` | always | declaration initializer, assignment, arithmetic and comparison operands, `return` |
| C3 | `u8` | `u64` | always | declaration initializer, assignment, arithmetic and comparison operands, `return` |
| C4 | `u8` | `usize` | `usize` width at least 8 (holds: 64) | declaration initializer, assignment, index, endpoint, arithmetic and comparison operands, `return` |
| C5 | `u32` | `u64` | always | declaration initializer, assignment, arithmetic and comparison operands, `return` |
| C6 | `u32` | `usize` | `usize` width at least 32 (holds: 64) | declaration initializer, assignment, index, endpoint, arithmetic and comparison operands, `return` |
| C7 | `u64` | `usize` | `usize` width exactly 64; target-conditional, admitted only because the pinned target has 64-bit `usize` | declaration initializer, assignment, index, endpoint, `@as` target, `@intCast` target, `return` |
| C8 | `usize` | `u64` | `usize` width exactly 64; same target-conditional precondition as C7 | declaration initializer, assignment, `@as` target, `@intCast` target, `return` |
| C9 | integer literal | `u8`, `u32`, `u64` or `usize` | `0 <= value <= 2^w - 1` for destination width `w`; elaboration-time range check; an out-of-range literal is rejected (X6) | every position expecting an integer type |
| C10 | `[]u8` | `[]const u8` | always; the result carries read-only mode, so writes through it are rejected (W1). The reverse direction is not admitted | declaration initializer, assignment |
| C11 | explicit `@as(T, e)` and `@intCast(e)` | `T` | admitted exactly when the pair (type of `e`, `T`) is C1-C10; neither form introduces a conversion the table does not already admit | wherever an expression is expected |
| C12 | `*Node` | `?*Node` | always; the non-null pointer becomes the optional pointer with the same address | record-unit declaration initializer, assignment, field store, `return`, and pointer-comparison unification |

The coercion sites are: the declaration initializer to an annotated type; the assignment
right-hand side to the binding's type; the byte-store value to `u8`; the load index, store index
and subslicing endpoints to `usize`; arithmetic operands resolved by C1-C6 and C9; comparison
operands resolved the same way; and the `return` value to the result type. In a record unit the
sites are the declaration initializer, the assignment right-hand side, the field-store value,
the `return` value, and pointer-comparison unification. Conditions are not a coercion site:
`if` and `while` require exactly `bool`.

C7 and C8 are admitted because `usize` is 64 bits at the pinned target. The elaborator must
refuse both pairs if the target changes (X7), and Z7's fixture comparison is where the pairs are
exercised against the pinned compiler.

Mixed `u64`/`usize` arithmetic and comparison are rejected as ambiguous (E6, E7, R12). The
explicit conversions are `@as(usize, e)` or `@as(u64, e)`, whose cast target supplies the known
expected type in which C7/C8 apply, and `@intCast(e)`, which takes that target from its
enclosing site and has no target type of its own.

### 9b. Rejected coercions

| ID | From | To | Why | Phase |
| --- | --- | --- | --- | --- |
| X1 | any of `u32`, `u64`, `usize` | a narrower unsigned type | narrowing is not admitted; for C2-C6 the reverse direction is the rejected direction, and C7/C8 are equal-width pairs whose refusal is X7 | elaborator |
| X2 | `[]const u8` | `[]u8` | a cast cannot discard the const qualifier; the read-only mode would be lost | elaborator |
| X3 | integer, or `bool` | `bool`, or integer (both directions) | no truthiness, and no integer-to-boolean or boolean-to-integer conversion | elaborator |
| X4 | signed integer | unsigned integer, and the reverse | signed types are outside the type table, so such a program is already rejected; the row states the refusal | elaborator |
| X5 | integer | slice, and slice to integer | a slice is a view descriptor, not a scalar | elaborator |
| X6 | integer literal outside the destination's range | that integer type | the literal value does not fit the destination width | elaborator |
| X7 | `u64` | `usize`, and `usize` to `u64` | the C7/C8 precondition fails at a target whose `usize` is not 64 bits | elaborator |
| X8 | slice | slice of a different element type | only byte slices are admitted, and element types must agree | elaborator |
| X9 | `?*Node` | `*Node` | an optional pointer may be null, so the narrowing is not admitted; only C12's widening direction exists | node elaborator |
| X10 | `*Node` or `?*Node` | `u32`, `bool`, or the reverse | a pointer is never coerced to or from a scalar, and the reverse direction is not admitted | node elaborator |

## 10. Rejections

Every rejection in this section reports the byte span of the offending token or construct; no
rejection is silent. Grammar-level rejections are reported by the parser, and type-level
rejections by the elaborator. A rejected program yields no partial core. The span requirement
comes from the theory handoff.

A reserved word (section 3) appearing where an identifier is expected is rejected by the parser
at that token's span, so a reserved spelling such as `null`, `pub`, `switch`, `comptime` or
`type` is refused as a name even where no R row names that spelling in construct position. A
function body that does not terminate is rejected at elaboration with the span of the body's
closing brace, as stated in section 5.

### 10a. Unsupported forms

| ID | Form or construct | Why it is outside the admitted surface | Phase |
| --- | --- | --- | --- |
| R1 | string and character literals, float literals, `undefined`, non-decimal integer literals, `_` digit separators, doc-comment semantics; in a scalar unit, `null` | outside the lexical grammar of section 3; `null` is admitted only as the record-unit literal N3 | parser |
| R2 | `@import`, file-scope declarations other than the record declaration and the single function, `test` blocks, `struct`, `union`, `enum` and `opaque` containers other than the admitted record declaration, `usingnamespace` | the unit is a scalar function or the record unit of section 5; imports and other containers are not admitted | parser |
| R3 | `pub`, `export`, `extern`, `inline`, `noinline`, `callconv`, `align`, varargs `...`, generic parameters, `comptime` parameters, a missing, `void` or slice result type, nested functions | only the function form of section 5 is admitted | parser |
| R4 | any type not in the seven-row scalar table and not a record-unit node type: signed integers, floats, `void`, `noreturn`, `type`, `anytype`, `comptime_int`, `comptime_float`, `c_int`, `isize`, vectors; in a record unit, `u8`, `u64`, `usize`, slices and arrays | the scalar type set is closed by section 4 and the record-unit type set by section 4a | parser |
| R5 | `*T`, `*const T`, `[*]T`, `&e`, `*p`, `@ptrCast`, `@alignCast`, `@ptrFromInt`, `@intFromPtr`; in a record unit, any pointer or optional form other than exactly `*Node` and `?*Node` | no address operation is admitted, and the record unit admits only T8 and T9 | parser |
| R6 | `[N]u8`, `[:0]u8`, `[*]u8`, `[]u16`, and the pointer-to-array type a string literal would have | arrays and non-byte slices are not admitted | parser |
| R7 | every call expression including method-call syntax, every builtin except `@as` and `@intCast`, `@as` to a type outside the table, `@as` on a pair outside C1-C10, `@intCast` with no expected type or on a pair outside C1-C10 | the grammar has no call production, and no builtin other than `@as` and `@intCast` is admitted | parser for a call or an unknown `@` token, elaborator for a rejected `@as` pair or `@intCast` operand |
| R8 | `*`, `/`, `%`, `<<`, `>>`, `&`, `\|`, `^`, `~`, unary `-`, `!`, unary `&`, unary `*`, `and`, `or`, chained comparisons | not among the operators of section 6 | parser |
| R9 | `switch`, `for`, labels, `break`, `continue`, `unreachable`, `defer`, `errdefer`, block expressions with a value, `if` or `while` used as an expression, `while` continue expressions, `while ... else` | the statement set is closed by section 7 | parser |
| R10 | `comptime` in any position, `asm`, `async` and `await`, `suspend` and `resume`, `nosuspend`, `@frame`, volatile access, atomics, concurrency, SIMD | outside the first grammar (see section 12) | parser |
| R11 | `var` without an initializer, an `undefined` initializer, multiple declarators in one statement, destructuring, `const` without an initializer | declarations are only S1 to S4, and every local requires an initializer | parser |
| R12 | `s1 == s2`, ordering on slices, and any comparison whose operands do not resolve to one admitted type by C1-C6 and C9 | comparison is limited to one resolved admitted type per expression (E7) | elaborator |
| R13 | every row of the rejected-coercion table (X1-X10), at any coercion site | those coercions are not admitted | elaborator for X1-X8, node elaborator for X9-X10 |
| R14 | bare expression statements, the empty statement `;`, `return;` without a value, `if` or `while` used where a value is expected | statements of section 7 are the only statement forms; a statement is never a value | parser |
| R15 | in a record unit: a non-`extern` record declaration, a third field, a trailing comma, a missing function after the record, a second function or further top-level declaration, `?T` or `*T` other than the two node types, `u8`/`u64`/`usize`/slice/array in a field or parameter, a field-store field name other than `payload` or `next` (`unsupportedField` at the field-postfix span), `p.? = v` as an assignment target, an `orelse` expression | the record unit grammar of sections 4a, 5, 6a and 7 is closed; each deviation is reported at its offending token or span | parser |
| R16 | in a record unit: a field read through `?*Node` (`fieldOnOptional`) or a non-pointer (`fieldOnNonPointer`), `.?` on a non-optional (`unwrapNonOptional`), `null` not at `?*Node` (`nullNeedsPointer`, including `null == null`), ordering or arithmetic on a pointer (`pointerOrdering`, `pointerArithmetic`), a non-pointer or `?*Node` field-store base (`fieldStoreBaseNotPointer`, `fieldStoreBaseOptional`), a non-`bool` condition (`nonBoolCondition`), an immutable write, a duplicate or reserved binding, a non-terminating body, a wrong record name or field name or field type, a byte store (`unsupportedStore`), `.len`/index/subslice/`@as`/`@intCast` (`unsupportedExpression`), an out-of-range literal, a literal with no expected type, and `?*Node → *Node` (`typeMismatch`) | the node elaborator's closed vocabulary `NodeErrorKind`; the scalar elaborator rejects a record unit as `.noFunction` at the module span because it has no scalar function | node elaborator, and scalar elaborator for the record-unit dispatch |

### 10b. Ill-typed writes

| ID | Form | Why it is ill-typed | Phase |
| --- | --- | --- | --- |
| W1 | store through a `[]const u8` view, including a `var` binding of type `[]const u8` and a `[]u8` value narrowed by C10 | the view's mode, not the underlying allocation's mutability, decides: the target of S6 must be T7 | elaborator |
| W2 | assignment to a `const` binding | the binding's value may not change. A `const` binding of type `[]u8` still permits stores through the slice, which is S6 and admitted | elaborator |
| W3 | assignment to a parameter | parameters are immutable | elaborator |
| W4 | byte store of a value not coercible to `u8`: a `bool`, a slice, a wider-integer value (narrowing is X1), or an out-of-range literal (X6) | the store value must coerce to `u8` | elaborator |
| W5 | store index not coercible to `usize`: a `bool`, a slice, or an out-of-range literal | the store index must be usable as `usize` | elaborator |
| W6 | assignment to a non-place: `.len`, a literal, a parenthesized expression, or the result of a load or subslicing | the left-hand side of S5 is a local name; S6 is the only store form, and its target is a plain local identifier subscripted once. A chained store's base, such as `y[0..1]` in `y[0..1][0] = v;`, is not a plain local identifier and is rejected with `nonStoreTarget` at the target span | parser for the syntactic shape, elaborator for the target's type |
| W7 | field store through a `?*Node` base, e.g. `q.payload = v;` with `q: ?*Node` | the base of S12 must be `*Node`; an optional base may be null, so it is rejected with `fieldStoreBaseOptional` at the base expression's span | node elaborator |
| W8 | field store through a non-pointer base, e.g. `x.payload = v;` with `x: u32` or `x: bool` | the base of S12 must be `*Node`; a non-pointer base is rejected with `fieldStoreBaseNotPointer` at the base expression's span | node elaborator |
| W9 | field store whose field name is not `payload` or `next`, e.g. `p.foo = 1;` in a record unit | S12 admits only `payload` and `next`; the parser rejects the field postfix with `unsupportedField "foo"` at its span (the dot through the field name) | parser |
| W10 | byte store in a record unit, or a field-store value not coercible to the field type | S12 is the only store form in a record unit; a byte store is `unsupportedStore "byte store"`, and a value of the wrong type is `typeMismatch` | node elaborator |

## 11. Binding to the implementation

Z3 (`Zigolean/Surface`) is the parser: it implements the lexical, scalar type, function,
expression and statement grammar of sections 3 to 7 and the record-unit grammar of sections 4a,
5, 6a and 7, and rejects everything outside it with the offending span. Z4 (`Zigolean/Elab`)
implements the scalar typing rules of sections 6 and 7, the coercion table of section 9, and
the rejection list of section 10 with spans, and produces the typed core defined by Z2. The
record unit's elaborator is `Zigolean.Elab.Node.elaborateNode : Surface → Except NodeError
NodeModule` in `Zigolean/Elab/Node.lean`; its closed `NodeErrorKind` vocabulary implements
sections 6a, 7 and 10 for record units, and its `NodeModule` carries the typed node core the
reversal and verification items consume. `Zigolean/Surface/Record.lean` defines the layout
facts of section 4b and proves them without an extra axiom. Z5 and Z6 consume section 8's
faults; Z7 exercises the admitted surface against the pinned compiler; Z9 and Z10 consume the
same surface for emission and simulation.

Both `Zigolean/Surface` and `Zigolean/Elab` exist at this revision and implement this document;
the `#guard` scenarios named in section 2a are the committed checks that execute the parser and
both elaborators at build time. The Z7 fixture comparison and the Z8 theorem do not exist, so
this document remains normative for both modules.

A directly constructed `Surface.Module` that places `*Node` or `?*Node` in `funcs` is outside
the scalar elaborator's domain: `parse` never produces such a module, because a record unit is
stored in `Module.nodeUnit` and its `funcs` is empty. The scalar `elabTy` maps the two node
types to `.usize` only to keep `elaborate` total; that image is not an admission of a node type
in a scalar function and does not make a directly constructed such module part of the admitted
surface. No scalar rejection constructor is added for this case.

Precedence of authority: this document is normative for those items. A disagreement is fixed
here first and in the consumer in the same change; no consumer may silently accept a form this
document does not admit. Trust: the parser and elaborator are trusted at the first delivery;
the Z7 fixture comparison is the conformance check, and the Z8 theorem is stated on the
elaborated core. Change procedure: adding a form requires the grammar row, the typing rule, the
coercion and rejection updates, and a fixture, matching the theory handoff's rule to add
features when a kernel supplies a concrete need and a test.

## 12. Non-goals

General `comptime`, arbitrary builtins and imports, raw pointer casts, allocation and
deallocation, error unions, floating point, SIMD, volatile access, and concurrency stay outside
the admitted surface. A scalar unit returns only a scalar type; a record unit returns one of
`bool`, `u32`, `*Node` or `?*Node`. Pointer arithmetic and pointer ordering stay outside both
units, and no pointer or optional form other than `*Node` and `?*Node` is admitted anywhere.
First-order calls arrive with a static call graph when an admitted program needs them.

Loop invariants and variants live in adjacent Lean declarations, not in the Zig text, so the
Zig files remain valid stock Zig under section 1's fixture constraint: they read every binding
they declare, mutate every `var` they declare, and place no statement after a terminating one.

## 13. Admitted examples

The `packNonzero` kernel from the theory handoff, verbatim:

```zig
fn packNonzero(src: []const u8, dst: []u8) usize {
    var i: usize = 0;
    var k: usize = 0;
    while (i < src.len) {
        const b = src[i];
        if (b != 0) {
            dst[k] = b;
            k = k + 1;
        }
        i = i + 1;
    }
    return k;
}
```

It uses declarations S1 and S4, assignment S5, byte store S6, block S7, `while` S10, `if`
without `else` S8, and `return` S11; and expressions E1, E3, E6, E7, E8 and E9, namely
integer literals, local references, ordinary addition, integer comparison, a byte load, and
`.len`. That this kernel lies in the admitted surface is the minimum coverage check for the
grammar: a form that `packNonzero` needs and this document omits would leave the first
demonstration outside the specified surface.

The kernel reads every binding it declares (`src`, `dst`, `i`, `k`, `b`), mutates its `var`
bindings `i` and `k`, and places no statement after a terminating one, so it satisfies
section 1's fixture constraint and passes the reference compiler's unused-binding,
never-mutated and unreachable-code checks.

### 13a. Admitted record units

The eleven admitted record units are constants in `Zigolean/Surface/Fixtures.lean`; the
parse contract's copies in `Zigolean/Surface/NodeContract.lean` are byte-identical, and
`Zigolean/Surface/NodeTests.lean` asserts that identity. Each unit is the shared header, one
blank line, and the function body, with no trailing newline; a fenced block below ends at its
closing fence, and the fixture string has no newline after its last source line. The shared
header is:

```zig
const Node = extern struct { payload: u32, next: ?*Node };
```

`nodeReverse`:

```zig
const Node = extern struct { payload: u32, next: ?*Node };

fn reverse(head: ?*Node) ?*Node {
    var prev: ?*Node = null;
    var curr: ?*Node = head;
    while (curr != null) {
        const n = curr.?;
        const next = n.next;
        n.next = prev;
        prev = n;
        curr = next;
    }
    return prev;
}
```

`nodePeek`:

```zig
const Node = extern struct { payload: u32, next: ?*Node };

fn peek(p: *Node) u32 { return p.payload; }
```

`nodeIsNull`:

```zig
const Node = extern struct { payload: u32, next: ?*Node };

fn isNull(p: ?*Node) bool { return p == null; }
```

`nodeSetPayload`:

```zig
const Node = extern struct { payload: u32, next: ?*Node };

fn setPayload(p: *Node, v: u32) u32 { p.payload = v; return p.payload; }
```

`nodeNext`:

```zig
const Node = extern struct { payload: u32, next: ?*Node };

fn nextOf(n: *Node) ?*Node { return n.next; }
```

`nodeUnwrap`:

```zig
const Node = extern struct { payload: u32, next: ?*Node };

fn deref(p: ?*Node) *Node { return p.?; }
```

`nodeSame`:

```zig
const Node = extern struct { payload: u32, next: ?*Node };

fn same(p: ?*Node, q: ?*Node) bool { return p == q; }
```

`nodeDiffers`:

```zig
const Node = extern struct { payload: u32, next: ?*Node };

fn differs(p: *Node, q: ?*Node) bool { return p != q; }
```

`nodeHasNext`:

```zig
const Node = extern struct { payload: u32, next: ?*Node };

fn hasNext(n: *Node) bool { return n.next != null; }
```

`nodePayloadZero`:

```zig
const Node = extern struct { payload: u32, next: ?*Node };

fn payloadZero(p: *Node) bool { return p.payload == 0; }
```

`nodeBump`:

```zig
const Node = extern struct { payload: u32, next: ?*Node };

fn bump(p: *Node) u32 { var v = p.payload; v = v + 1; return v; }
```

Each unit satisfies section 1's fixture constraint: every binding is read, every `var` is
mutated, and no statement follows a terminating one. For each fixture the probe file is exactly
the fixture bytes followed by `"\ncomptime { _ = &<function>; }\n"`, and the acceptance
invocation is:

```bash
nix develop --offline -c zig build-obj <file>.zig -target x86_64-linux-gnu -femit-bin=<file>.o
```

This was executed for all eleven units on 2026-12-01; each exited 0 with no compiler output
(the dev shell prints only its Git-tree dirty warning). The observed exit statuses were:
`nodeReverse` 0, `nodePeek` 0, `nodeIsNull` 0, `nodeSetPayload` 0, `nodeNext` 0, `nodeUnwrap` 0,
`nodeSame` 0, `nodeDiffers` 0, `nodeHasNext` 0, `nodePayloadZero` 0, `nodeBump` 0.
