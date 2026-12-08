# JSON memory-safety: access inventory

Base revision `a7700163acd5c2cd63f6ee8e6655869901eb8dee`.

This document inventories the JSON writer, staging, and walk pointer and slice
access sites, records which of them the Lean model expresses with
`PtrDesc`/`Ptr` and which with `SliceDesc`/`Slice`, marks the sites that are
opaque C or Zig, and names the lane that owns each. It is an inventory, not a
proof, and it establishes no memory-safety claim about a JSON document, a walk,
a writer body, or a compiled program.

## 1. The machines and the interface

The interface lives in `Zigolean.Semantics.Exec.MemSafe` and is stated over the
executable core machine of `Zigolean/Semantics/Exec/Config.lean`: a `Config`
(:30) of `locals`, `heap`, `ctrl`, and `frames`, whose control `Ctrl` (:22) has
the `faulted (f : Fault)` constructor, `Fault` (`Zigolean/Semantics/Exec/Value.lean:14`)
has the `mem (f : MemFault)` constructor, and `MemFault`
(`Zigolean/Semantics/Model/Access.lean:14`) is the four-constructor memory fault
(`deadAllocation`, `outOfBounds`, `uninitializedRead`, `readOnlyWrite`). `Step`
(`Zigolean/Semantics/Exec/Step.lean:101`) is the one-step relation, `Steps`
(:135) its length-indexed closure over the step function `step` (:87), and
`step_deterministic` (:145) and `Step.ctrl_run` (:150) are the determinism facts
the interface uses.

A second machine shares the same fault vocabulary: `ECtrl`, `EConfig`, `EStep`,
and `ESteps` of `Zigolean.JsonSurface.DenoteExt.Core` (:390, :398, :859, :913),
with the same `Fault` and `MemFault`. There is no simulation from the extended
machine into the core machine: that module's header (:1-20) records that the
core step relation is exhausted over `Core.Stmt`, `Core.Expr`, and `Exec.Value`,
which is why the extended machine exists. `MemSafe` is therefore generic in its
reachability relation, and `memSafe_of_reach` needs only that relation's
transitivity. The extended machine's instantiation (`EReachable`,
`EMemFaultTerminal`, `ENoMemFault`, stated with `ESteps`) belongs in the
extended machine's own file and is not shipped with this inventory.

The module declares the following, all in `Zigolean.Semantics.Exec`:

| Declaration | Statement |
| --- | --- |
| `MemSafe reach memBad c` | `∀ c', reach c c' → ¬ memBad c'`, generic in `C`, `reach`, and `memBad` |
| `MemFaultTerminal c` | `∃ f : MemFault, c.ctrl = .faulted (.mem f)` |
| `Reachable c c'` | `∃ n : Nat, Steps n c c'` |
| `NoMemFault c` | `MemSafe Reachable MemFaultTerminal c` |
| `memSafe_of_reach` | the interface carried across one reachability step |
| `steps_trans`, `reachable_refl`, `reachable_trans` | `Steps` and `Reachable` compose; reachability is reflexive |
| `noMemFault_of_reachable` | `NoMemFault c` and `Reachable c c'` give `NoMemFault c'` |
| `NormalTerminal c` | `c.ctrl = .done ∨ ∃ v : Value, c.ctrl = .ret v` |
| `normalTerminal_not_memFault`, `normalTerminal_not_run`, `memFaultTerminal_not_run` | constructor disjointness |
| `not_step_of_normalTerminal`, `not_step_of_memFaultTerminal` | a terminal control admits no step |
| `ReachesNormal c` | `∃ n c', Steps n c c' ∧ NormalTerminal c'` |
| `steps_no_memFaultTerminal` | a run to a normal terminal visits no memory-fault terminal |
| `noMemFault_of_reachesNormal` | `ReachesNormal c → NoMemFault c` |
| `CheckedRead`, `CheckedWrite`, `CheckedPtrRead`, `CheckedPtrWrite` | the model's fault query returns `none` |
| `checkedRead_iff`, `checkedWrite_iff`, `checkedPtrRead_iff`, `checkedPtrWrite_iff` | the query is settled exactly when the operation succeeds |

`steps_no_memFaultTerminal` aligns two runs from one configuration by
`step_deterministic`: the shorter run's end reaches the longer run's end, and a
normal terminal has no step, so no faulted terminal can lie on the run.

The theory bridge `Zigolean.Theory.Source.MemSafe` imports
`Zigolean.Theory.Source.Basic` and the interface, and proves
`reachesNormal_of_terminatesTo` (`∃ n, ∃ l, Steps n c ⟨l, h, .ret v, []⟩` is a
normal-terminal run), `terminatesTo_noMemFault`, and
`sourceTotalCorrect_noMemFault` (`SourceTotalCorrect` unchanged, its
precondition supplied).

## 2. How the model expresses an access

The model has exactly three access forms. The site tables in §3 classify every
row by one of them.

### 2.1 `Ptr`: the writer's descriptors and pointer-shaped expressions

The writer's Lean development carries its two buffers as `PtrDesc`
(`Zigolean/Core/Alloc.lean:48`): `PushRecPre` (`Zigolean/Writer/PushRecDefs.lean:61`)
binds `rec cnt : PtrDesc`, states the count read as `Ptr.read? cnt h 0 = .ok k`
(`countValue`, :76), the count fault query as `Ptr.writeFault? cnt h 0 = none`
(`countWritable`, :77), and bounds the tape range with
`rec.offset + capacity * rec.elem.bytes ≤ a.extent` (`tapeExtent`, :79).
`PushRecPost` (:94) restates the advanced count with `Ptr.read?`. The body
`pushRecBody` (`Zigolean/Writer/PushRecSource.lean:65`) is the pinned source's
resolved form: `SStmt.ptrStore` (:68) and `SStmt.derefStore` (:81) are the two
stores; resolution maps a `[*]T` store to `SStmt.ptrStore`
(`Zigolean/JsonSurface/DenoteExt/Resolve.lean:526`), and the extended machine
runs it through `stepPtrStoreE`/`stepDerefStoreE`
(`Zigolean/JsonSurface/DenoteExt/Core.lean:759, :775`) and `storePtr?`
(:564-568), i.e. `Ptr.write?` (`Access.lean:140`). The pointer-shaped model
expressions `ptrLoad` and `derefPtr` (:142-149) read through `loadPtr?`
(:555-557), i.e. `Ptr.read?` (`Access.lean:108`).

The fault queries are `Ptr.readFault?` (`Access.lean:90`) and
`Ptr.writeFault?` (:118); `CheckedPtrRead` and `CheckedPtrWrite` name the query
returning `none`, and `checkedPtrRead_iff` and `checkedPtrWrite_iff` bridge it to
`Ptr.read?` and `Ptr.write?`.

### 2.2 `Slice`: the core store and the model's byte-slice forms

`SliceDesc` (`Zigolean/Core/Alloc.lean:21`) is the slice descriptor. The model's
slice accesses are `EExpr.loadByte` (`DenoteExt/Core.lean:142`), evaluated by
`Slice.read?` (:619; `Access.lean:52`); `EExpr.subslice` (:145) via
`Slice.subslice?` (`Access.lean:68`); and the core `store` statement
(`Zigolean/Semantics/Exec/Step.lean:41-61`), whose extended counterpart writes
through `Slice.write?` (`DenoteExt/Core.lean:826`; `Access.lean:61`). The fault
queries are `Slice.readFault?` (`Access.lean:30`) and `Slice.writeFault?` (:41);
`CheckedRead` and `CheckedWrite` name the query returning `none`, and
`checkedRead_iff` and `checkedWrite_iff` bridge it to the operations.

`DenoteExt/Core.lean:573` is the start of `evalE`, not an access site; the
accesses are the `loadByte` case at :619 and the store case at :826.

### 2.3 Total index functions, opaque at the native boundary

The walk source's own buffers are neither `Ptr` nor `Slice` anywhere in the Lean
tree. `json-surface/checks/kernel/json/zig/walk.zig` declares no `[]u8` or
`[]const u8`, uses no slicing, no `std.mem.*`, no `@memcpy`, and no allocation
(the file is 815 lines; the only casts are the two `@ptrCast` word loads at
:214 and :265, and `@alignCast`, `@ptrFromInt`, `opaque`, and `unsafe` do not
occur in it or in `walk_parity.zig` and `walk_matched.zig`). Every buffer is a
caller-supplied `[*]u8`/`[*]const u8`/`[*]u32`/`[*]u64`.

The parser development models the same buffers as `List Nat` (or `List UInt8`)
read through total index functions with a defined past-the-end value, not as
descriptors over a heap:

- `ModelFull.epAt (base : PhaseInput) (k : Nat)` reads `PhaseInput.ep` and
  returns the sentinel `base.n` past the array
  (`Zigolean/ParserProof/ModelFull/Containers.lean:55`).
- `PhaseState.doc`, `PhaseState.win`, `PhaseState.scratch`, `PhaseState.tape`
  are `List Nat` (`Zigolean/ParserProof/Core/State.lean:88-91`); `PhaseInput.ep`
  and `PhaseInput.xp` are `List Nat` (:100-105).
- `Stage1.epAt (ep : List Nat) (n k : Nat)` is `ep.getD k n`
  (`Zigolean/ParserProof/Stage1/Defs.lean:62`), and `Stage1.entryArray`
  (:59) derives the entry array from the document bytes.
- `ModelFull.stagingBase (n lim epLen : Nat) : PhaseInput` builds the staging
  input from `List.range epLen`; `stagingBaseOf (n lim : Nat) (ep : List Nat)`
  takes the entry array explicitly, so a witness can pin the padded shape
  (`Zigolean/ParserProof/ModelFull/Depth.lean:67,71`). The staging pass that
  produces the real entry array is external and is lane M2's.

At the native boundary these sites are opaque: the walk is compiled stock Zig,
its extern bodies are trusted, and the staging pass is outside this repository.
No `ep`, `xp`, `b`, or `win` row in the `walk.zig` tables below is classified
`Ptr` or `Slice`; those buffers are read through the index functions above. The
writer's `rec` tape rows are the exception: the writer development models the
same buffer as a `PtrDesc`, and the walk's `ParserProof` model keeps the tape as
`PhaseState.tape` (see §3.1).

The `scratch` destination and read at `walk.zig:345, 364, 383, 389` is recorded
in §3.1 as opaque.

## 3. Source sites

### 3.1 Tape records and walk buffers (`walk.zig`)

| Site | Buffer and operation | Direction | Model form | Lane |
| --- | --- | --- | --- | --- |
| `walk.zig:144` | `Writer.rec: [*]u64`, the tape buffer declaration | — | writer: `PtrDesc` (`PushRecDefs.lean:61`); walk: `PhaseState.tape`, a list (`ParserProof/Core/State.lean:91`); opaque at the native boundary | M1 |
| `walk.zig:152` | `Writer.push`: `rec[count] = tag \| (start << 4) \| (stop << 34)` | write | writer: `Ptr.write?` (`PushRecDefs.lean:77`; `PushRecSource.lean:68`; `PushRecProof.lean:1145`); walk: `PhaseState.tape`; opaque at the native boundary | M1 |
| `walk.zig:424` | `pushRec`: the same packed word through a caller `[*]u64` | write | writer: `Ptr.write?` (`PushRecProof.lean:1145`); walk: `PhaseState.tape`; opaque at the native boundary | M1 |
| `walk.zig:161-168` | `Ctx.tw.rec`, the embedded writer's tape buffer | — | writer: `PtrDesc`; walk: `PhaseState.tape`; opaque at the native boundary | M1 |
| `walk.zig:162-168` | `Ctx` fields `win`, `b`, `ep`, `xp`, `nxp`, `scratch` | — | index functions over `PhaseState`/`PhaseInput`; opaque at the native boundary | M3 |
| `walk.zig:345, 364, 383, 389` | `c.scratch` passed to `llzig_string_body` as its mutable `dst: [*]u8` (write) and read by `llzig_body_scan` through the `p = c.scratch` branch (read) | write and read | opaque extern body; the walk model's `PhaseState.scratch` is a `List Nat` (`ParserProof/Core/State.lean:90`), but the byte writes occur inside the trusted C body `c_helpers.c:37-58` | M4 for the trusted extern body; M3 for the scratch pointer |
| `walk.zig:708-717` | `walk` parameters `doc`, `win`, `n`, `ep`, `xp`, `nxp`, `any_hi`, `scratch` | — | the listed buffers are index functions, while `n` is a length and `any_hi` a flag (`lim` and `rec` are the separate rows below); opaque at the native boundary | M3 |
| `walk.zig:708-717` | `walk` parameter `lim` | — | staged limit record; opaque at the native boundary | M2 |
| `walk.zig:708-717` | `walk` parameter `rec` | write | writer: `PtrDesc` and `Ptr.write?`; walk: `PhaseState.tape`; opaque at the native boundary | M1 |
| `walk.zig:778-787` | `walkNopol` parameters of the same shape | — | ABI surface of an exported entry; its `rec` is the writer's buffer (M1) and its `lim` the staged limit (M2); opaque at the native boundary | M4 |
| `walk.zig:797-806` | `walkPol` parameters of the same shape | — | ABI surface of an exported entry; its `rec` is the writer's buffer (M1) and its `lim` the staged limit (M2); opaque at the native boundary | M4 |

### 3.2 `ep`, `xp`, and window reads (`walk.zig`)

| Site | Buffer and operation | Direction | Model form | Lane |
| --- | --- | --- | --- | --- |
| `walk.zig:412, 472, 481, 504, 520, 531, 539, 545, 559, 579, 593, 599, 759` | `ep[k]`: entry-array reads through `[*]const u32` | read | `ModelFull.epAt` / `Stage1.epAt` over `PhaseInput.ep`; opaque at the native boundary | M3 |
| `walk.zig:302, 303, 343, 344` | `xp[xj]`: escape-position reads through `[*]const u32` | read | `PhaseInput.xp` with `getD`; opaque at the native boundary | M3 |
| `walk.zig:313, 337` | derived body start `win + quote + 1` | pointer arithmetic | index arithmetic over `PhaseState.win`; opaque at the native boundary | M2 |
| `walk.zig:352` | `win[off]` inside the string-body refusal check | read | `PhaseState.win`; opaque at the native boundary | M3 |

### 3.3 Document and read-surface byte reads (`walk.zig`)

| Site | Buffer and operation | Direction | Model form | Lane |
| --- | --- | --- | --- | --- |
| `walk.zig:211, 212, 223, 228, 230, 231, 236, 238, 242, 244, 246, 247, 251, 276` | `p[i]`/`q[i]`: byte reads through the `[*]const u8` passed to the number, literal, and skip helpers | read | `PhaseState.doc`/`docBytes`; opaque at the native boundary | M3 |
| `walk.zig:448, 507, 514, 535, 549, 562, 582, 603, 633, 636, 638, 699` | `b[pu]`/`b[nu]`/`b[ip - 1]`/`b[ee]`: byte reads through the selected document or padded window | read | `PhaseState.doc` or `PhaseState.win`; opaque at the native boundary | M3 |

### 3.4 Pointer arithmetic and word loads (`walk.zig`)

| Site | Buffer and operation | Direction | Model form | Lane |
| --- | --- | --- | --- | --- |
| `walk.zig:213` | `p + i`: a many-item pointer advanced by a checked index | arithmetic | index arithmetic; opaque at the native boundary | M2 |
| `walk.zig:641, 678` | `b + p`: the selected buffer advanced to the span start | arithmetic | index arithmetic; opaque at the native boundary | M2 |
| `walk.zig:725` | window selection `if (cfg.padded_base) win else doc` | arithmetic | index selection; opaque at the native boundary | M2 |
| `walk.zig:214` | `@ptrCast` to `*align(1) const @Vector(16, u8)` and a 16-byte load | read | opaque at the native boundary | M3 |
| `walk.zig:265` | `@ptrCast` to `*align(1) const u64` and an 8-byte load | read | opaque at the native boundary | M3 |

### 3.5 Scalar out-parameter dereferences (`walk.zig`)

| Site | Buffer and operation | Direction | Model form | Lane |
| --- | --- | --- | --- | --- |
| `walk.zig:225, 233, 239, 248, 254` | `errp.*`: refusal offset out-parameter | write | opaque at the native boundary | M3 |
| `walk.zig:273, 277, 282` | `ei.*`: literal cursor out-parameter | write | opaque at the native boundary | M3 |
| `walk.zig:321, 322, 393, 394` | `c.refuse_reason.*`, `c.refuse_offset.*` | write | opaque at the native boundary | M3 |
| `walk.zig:425` | `count.* += 1` in `pushRec` | read and write | writer: `Ptr.write?` on `cnt` (`PushRecDefs.lean:77`; `PushRecProof.lean:1175`); walk: `PhaseState.count`; opaque at the native boundary | M3 |
| `walk.zig:452-468` | the object/array step's `k.*` and `count.*` cursor reads and writes | read and write | opaque at the native boundary | M3 |
| `walk.zig:473, 476, 478` | `k.*`, `c.tw.count = count.*`, `count.* = c.tw.count` | read and write | opaque at the native boundary | M3 |
| `walk.zig:762-764` | `count.*`, `refuse_reason.*`, `refuse_offset.*` at walk exit | write | opaque at the native boundary | M3 |

### 3.6 Exported entries and the C driver

| Site | Buffer and operation | Direction | Model form | Lane |
| --- | --- | --- | --- | --- |
| `walk_parity.zig:13, 14` | `@export` of `leanllvm_json_zig_walk_nopol` and `leanllvm_json_zig_walk_pol` | — | opaque: outside the Lean tree | M4 |
| `walk_matched.zig:26, 27, 28` | `@export` of `leanllvm_json_zig_walk_val_nopol`, `_val_pol`, `_empty` | — | opaque: outside the Lean tree | M4 |
| `Driver.c:44, 49, 54` | C declarations of the three `walk_matched.zig` export symbols | — | opaque: outside the Lean tree | M4 |

### 3.7 Writer sites in Lean

| Site | Buffer and operation | Direction | Model form | Lane |
| --- | --- | --- | --- | --- |
| `PushRecSource.lean:65` | `pushRecBody`, the resolved pinned body | — | `Ptr` | M1 |
| `PushRecSource.lean:68` | `SStmt.ptrStore` of the packed word at `rec[count]` | write | `Ptr.write?` via `stepPtrStoreE` | M1 |
| `PushRecSource.lean:81` | `SStmt.derefStore` advancing `count` | write | `Ptr.write?` via `stepDerefStoreE` | M1 |
| `PushRecDefs.lean:61` | `PushRecPre` | — | `PtrDesc` for `rec` and `cnt` | M1 |
| `PushRecDefs.lean:76` | `countValue`: `Ptr.read? cnt h 0 = .ok k` | read | `Ptr.read?` | M1 |
| `PushRecDefs.lean:77` | `countWritable`: `Ptr.writeFault? cnt h 0 = none` | write query | `Ptr.writeFault?` | M1 |
| `PushRecDefs.lean:79` | `tapeExtent`: `rec.offset + capacity * rec.elem.bytes ≤ a.extent` | capacity bound | `PtrDesc` fields and the heap's allocation extent | M2 |
| `PushRecDefs.lean:94` | `PushRecPost`, including the advanced `Ptr.read?` | read | `Ptr.read?` | M1 |
| `PushRecProof.lean:1281` | `pushRec_correct_core`: the `ESTeps` run of `toEStmt pushRecBody` | — | `ESTeps` over the extended machine, whose stores are `Ptr.write?` | M1 |
| `Callers/Contract.lean:56` | `run_post`, the writer contract at a satisfied precondition | — | `Ptr` writer contract | M1 |
| `Callers/Contract.lean:115` | `openObject_contract` at `walk.zig:453`'s call | — | `Ptr` writer contract | M1 |
| `Callers/Contract.lean:130` | `objectLoop_contract` at the three object kinds | — | `Ptr` writer contract | M1 |

The writer body's own resolved source is reached through
`Resolve.lean:204-224` for reads (a `[*]T` index resolves to `SExpr.ptrLoad`)
and `Resolve.lean:526` for stores (a `[*]T` store resolves to
`SStmt.ptrStore`).

### 3.8 Core and extended machine sites in Lean

| Site | Buffer and operation | Direction | Model form | Lane |
| --- | --- | --- | --- | --- |
| `DenoteExt/Core.lean:390, 398, 859, 913` | `ECtrl`, `EConfig`, `EStep`, `ESteps`: the second machine's vocabulary | — | the extended machine's own step relation, sharing `Fault`/`MemFault` | M1 |
| `DenoteExt/Core.lean:142-149` | `EExpr.loadByte`, `subslice`, `ptrLoad`, `derefPtr` | — | `loadByte`/`subslice` are `Slice`; `ptrLoad`/`derefPtr` are `Ptr` | M1, M3 |
| `DenoteExt/Core.lean:573` | `evalE`'s start, not an access site; its accesses are the `loadByte` case at :619 and the store case at :826 | — | — | — |
| `DenoteExt/Core.lean:555-557` | `loadPtr?` through `Ptr.read?` | read | `Ptr.read?` | M1 |
| `DenoteExt/Core.lean:564-568` | `storePtr?` through `Ptr.write?` | write | `Ptr.write?` | M1 |
| `DenoteExt/Core.lean:619` | `Slice.read?` in the `loadByte` case of `evalE` | read | `Slice.read?` | M3 |
| `DenoteExt/Core.lean:826` | `Slice.write?` in the extended store case | write | `Slice.write?` | M2 |
| `Step.lean:41-61` | the core `store` statement's `Slice.write?` and its `.mem` fault | write | `Slice.write?` | M2 |
| `DenoteExt/Core.lean:759` | `stepPtrStoreE` | write | `storePtr?` → `Ptr.write?` | M1 |
| `DenoteExt/Core.lean:775` | `stepDerefStoreE` | write | `storePtr?` → `Ptr.write?` | M1 |

## 4. Opaque boundary

Every row below is outside the Lean claim: trusted, compiled, or absent from
the repository. `Zigolean/ReleaseFast/Safety/Boundary.lean:38` already
registers the five source-to-native obstacles (`externBodyTrust`,
`cMemoryAbiFidelity`, `stockZigTranscription`, `noFallback`, `writerContract`);
this document neither restates nor extends that register.

| Item | Where it appears | Status | Lane |
| --- | --- | --- | --- |
| `llzig_string_body`, `llzig_gap_recover`, `llzig_body_scan`, `llzig_source_offset`, `llzig_validate_body` | declared `walk.zig:108-141` (`:108, :120, :130, :131, :132`); registered `Zigolean/Externs/Basic.lean:227-353`; contracts `Zigolean/Externs/Contracts.lean`; trust records `Zigolean/ParserProof/Consume/Assumptions.lean:44-95`; called at `walk.zig:345` (`llzig_string_body`) and `walk.zig:364, 389` (`llzig_body_scan`), with `p = c.scratch` at `walk.zig:383` | trusted bodies, not modelled | M4 |
| The five `@export`ed Zig entry symbols | `walk_parity.zig:13-14`; `walk_matched.zig:26-28`; C declarations `Driver.c:44-54` | compiled stock Zig | M4 |
| The compiled/native path | `nativeTapeRun`, `@[extern "leanllvm_json_tape_native"]`, `opaque` (`vendor/leanllvm-json/LeanLLVM/JSON/ParseNative.lean:116-118`); vendor externs `SkipNative.lean:42-43, 92-93, 99-100`; `implemented_by` (`Parse.lean:776`) | no source-to-native correspondence; no `@[extern]`, `opaque`, or `implemented_by` declaration exists under `Zigolean/` | M4 |
| The C staging pass | `tape_flat.c`, compiled as `leanllvm_json_tape_flat_zig` (`walk.zig:6-8`) | not in this repository; capacity and offset arithmetic unproved here | M2, M4 |
| The writer contract at the callers | `PushRecPre` → `PushRecPost` (`PushRecDefs.lean:61, :94`), proved for the pinned body (`PushRecProof.lean:1281`); consumed at the staged capacity by the ReleaseFast boundary item `writerContract` (`Boundary.lean:43`) | proved in Lean; the staged-capacity consumption is the ReleaseFast boundary item, not this document | M1 |

## 5. Lane ownership

| Lane | Paths | Sites it owns |
| --- | --- | --- |
| M1 writer | `Zigolean/Writer/*`, `Zigolean/JsonSurface/Writer/*` | tape writes `walk.zig:152, 424`; `pushRecBody` (`PushRecSource.lean:65`); `PushRecPre`/`PushRecPost` (`PushRecDefs.lean:61, 94`); the `ESTeps` run of `pushRec_correct_core` (`PushRecProof.lean:1281`) |
| M2 capacity and offset arithmetic | `stagingBase`/`stagingBaseOf` (`ModelFull/Depth.lean:67,71`); staging and tape bounds | tape capacity and extent (`PushRecDefs.lean:79`), offset arithmetic `walk.zig:213, 641, 678, 725`, derived body starts `:313, :337`, entry-array bound (`Zigolean/ReleaseFast/Safety/Access.lean:58`), and the external staging pass |
| M3 pointer audit | `ep`/`xp`/`scratch` and walk pointer and byte reads | the `ep` rows, the `xp` rows, the document/read-surface byte rows, the `@ptrCast` word loads, and the scalar out-parameter dereferences |
| M4 native boundary | externs, C, Zig build | the five `llzig_*` symbols, the exported entry symbols, and the compiled/native path |
| M5 composition and release | release claim | the composition of M1-M4; no site of its own |

## 6. What each lane may rely on

| Lane | May cite |
| --- | --- |
| M1 | `MemSafe`, `NoMemFault`, `ReachesNormal`, `noMemFault_of_reachesNormal`, `CheckedPtrWrite`, `CheckedPtrRead`, `checkedPtrWrite_iff`, `checkedPtrRead_iff`, and its own `EReachable`/`EMemFaultTerminal`/`ENoMemFault` instantiation |
| M2 | `CheckedPtrWrite`, `CheckedWrite`, `MemFaultTerminal`, and the offset fields of `PtrDesc`/`SliceDesc` unchanged |
| M3 | `CheckedRead`/`CheckedPtrRead` and their `iff`s only for an access its lane models as `Slice`/`Ptr`; for the walk's current `ParserProof` model the obligations are the total-function bounds (`epAt`, the `PhaseState`/`PhaseInput` lists), which this module does not restate |
| M4 | nothing in `Zigolean.Semantics.Exec.MemSafe`; the boundary is opaque by construction |
| M5 | `MemSafe`/`NoMemFault` as interface vocabulary only, never as a whole-JSON claim |

The extended machine's instantiation is stated with its own step relation, in
the extended machine's file, and is not shipped with this inventory:

```lean
def EReachable (c c' : EConfig) : Prop := ∃ n : Nat, ESteps n c c'
def EMemFaultTerminal (c : EConfig) : Prop :=
  ∃ f : MemFault, c.ctrl = .faulted (.mem f)
def ENoMemFault (c : EConfig) : Prop := MemSafe EReachable EMemFaultTerminal c
```

`ESteps` composes the way `steps_trans` composes `Steps`, so `memSafe_of_reach`
applies with `EReachable`'s transitivity.

The pointer audit's own record is [`json-surface-memory-audit.md`](json-surface-memory-audit.md): the three models, the facts proved in each, and the sites left opaque.

## 7. Outside this document

Four things remain outside every claim made here:

1. **The opaque C/Zig externs.** The five `llzig_*` symbols are declared at
   `walk.zig:108-141`, registered with contracts and trust records in
   `Zigolean/Externs/Basic.lean:227-353`, `Zigolean/Externs/Contracts.lean`, and
   `Zigolean/ParserProof/Consume/Assumptions.lean:44-95`. Their bodies are
   trusted, not modelled.
2. **The compiled/native path.** No source-to-native correspondence, no C
   memory or ABI fidelity, and no stock-Zig transcription is proved. The Lean
   entry is the vendored opaque `nativeTapeRun`
   (`vendor/leanllvm-json/LeanLLVM/JSON/ParseNative.lean:116-118`).
3. **The staging pass.** `tape_flat.c` is compiled as
   `leanllvm_json_tape_flat_zig` (`walk.zig:6-8`); the file is not in this
   repository, and its capacity and offset arithmetic belongs to lane M2.
4. **The existing, differently scoped memory claims.** `covered_mem_safe`
   (`Zigolean/ParserProof/Provenance/Safety.lean:32`),
   `staged_mem_safe` (`Zigolean/ReleaseFast/Safety/Access.lean:123`),
   `WalkHeapSafe` (`Zigolean/ReleaseFast/Public/Walk.lean:114`), and
   `walkAdmitted_memSafe` (:322) are heap-level facts about the
   `PhaseState`/`Heap`/`Ctor` development. None of them is `NoMemFault`, and
   this document neither reuses, restates, nor weakens them.
