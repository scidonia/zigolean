/-
# Parser source refinement and the exact unencoded wall

The source-encoded parser leaves have exact pinned source slices and Z0
denotations.  This module bundles those source-to-model facts: `isWs`,
`isDigit`, `isRunEnd`, and `isNoncharacter` denote the predicates used by the
fused parser model, the `specialMask` slice denotes the lane-wise vector mask
over a 32-byte block, the newly encoded `Hex4`/`hex4At` slice denotes the
source hex escape decoder table over four initialized bytes, and
`sink.hasNoncharByte` denotes the vector-block and scalar-tail byte scan over an
initialized document buffer, and `sink.numGrammar` denotes the 16-lane
digit-run probe and scalar number grammar over an initialized `n+16`-byte
buffer with `n+16 < 2^64`.  The fused parser's `digitRun` and `digitValue`
slices are source-encoded and denoted over the packed digit-run word and its
decoded value.

The shipped parser entry and the main parser methods remain outside the source
encoder and the Z0 subset; `parserSourceWalls` names 31 unencoded parser-path
slices (the fused entry/parser methods and the remaining sink lexical/walk
functions) with their working-file anchors and blocking source forms.  The
shipped `sink.neLit` slice is source-encoded and denoted over an initialized
eight-byte buffer and eight-byte `ei` target.  The shipped `sink.utf8TailComplete`,
`sink.rejectOf`, `isAscii`, and `shortUtf8` slices are source-encoded from their
pinned slices and denote their models over the `c_int` bit pattern or
initialized document buffers.  The
shipped `Parser.fail`/`Parser.failDepth` slices are source-encoded and marked
by the pinned `Refusal` and `Parser` plain-struct field layouts, which are
externally supplied model facts rather than source-derived ABI.  The shipped
`sink.walkInvalid`/`sink.walkLimit` slices are source-encoded and
denoted over the `LoadsError` record layout, which is an externally supplied
x86-64 C ABI `LayoutTable` fact rather than derived from the struct
declaration.  No `RefinesSource` claim is made for the shipped parser entry.
-/
import Zigolean.ParserProof.FusedRefinement.Assumptions
import Zigolean.Theory.ZigSubset.SourceClosure.Encoded
import Zigolean.Theory.ZigSubset.SourceClosure.Hex4
import Zigolean.Theory.ZigSubset.SourceClosure.PointerFields
import Zigolean.Theory.ZigSubset.SourceClosure.ErrorFlow
import Zigolean.Theory.ZigSubset.SourceClosure.NeLit
import Zigolean.Theory.ZigSubset.SourceClosure.SpecialMask
import Zigolean.Theory.ZigSubset.SourceClosure.HasNonchar
import Zigolean.Theory.ZigSubset.SourceClosure.NumGrammar
import Zigolean.Theory.ZigSubset.SourceClosure.ReduceOr
import Zigolean.Theory.ZigSubset.SourceClosure.RejectOf
import Zigolean.Theory.ZigSubset.SourceClosure.Utf8Tail
import Zigolean.Theory.ZigSubset.SourceClosure.AsciiScan
import Zigolean.Theory.ZigSubset.SourceClosure.ShortUtf8
import Zigolean.Theory.ZigSubset.SourceClosure.WalkLeaves
import Zigolean.ParserProof.ModelFused.Bytes
import Zigolean.ParserProof.Core.Phases
import LeanLLVM.JSON.Bytes

set_option autoImplicit false

namespace Zigolean.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zigolean.Theory.ZigSubset
open Zigolean.Theory.ZigSubset.SourceClosure

/-- The supported parser source subset: each pinned source slice is encoded by
the repository source encoder and its Z0 program denotes the model predicate
or source table operation. -/
theorem parserLeafSourceRefinement :
    (∀ (c : Nat), c < 2 ^ 8 →
      ∃ v st, runRaw isWsProgram ExternOracle.never 63
          [Val.scalar (.int false 8 c)] = .ok v st ∧
        v = .scalar (.bool (Zigolean.ParserProof.Core.isWsSpace c))) ∧
    (∀ (c : Nat), c < 2 ^ 8 →
      ∃ v st, runRaw isDigitProgram ExternOracle.never 63
          [Val.scalar (.int false 8 c)] = .ok v st ∧
        v = .scalar (.bool
          (Zigolean.ParserProof.ModelFused.isDigit (UInt8.ofNat c)))) ∧
    (∀ (b : UInt8),
      ∃ v st, runRaw isRunEndProgram ExternOracle.never 63
          [Val.scalar (.int false 8 b.toNat)] = .ok v st ∧
        v = .scalar (.bool
          (Zigolean.ParserProof.ModelFused.isRunEnd b))) ∧
    (∀ (cp : Nat), cp < 2 ^ 32 →
      ∃ v st, runRaw isNoncharacterProgram ExternOracle.never 32
          [Val.scalar (.int false 32 cp)] = .ok v st ∧
        v = .scalar (.bool (LeanLLVM.JSON.IsNoncharacter cp))) ∧
    (∀ (b0 b1 b2 b3 : UInt8),
      ∃ v st, call hex4AtProgram ExternOracle.never 100 hex4AtProgram.entry
          [hexArgVal] (hexStartState b0 b1 b2 b3) = .ok v st ∧
        v = .strct hex4Ty
          [("cp", .scalar (.int false 32 (hex4Cp b0 b1 b2 b3))),
           ("ok", .scalar (.bool (hex4Ok b0 b1 b2 b3)))]) :=
  ⟨fun c hc => isWs_program_denotation c hc,
   fun c hc => isDigit_program_denotation c hc,
   fun b => isRunEnd_program_denotation b,
   fun cp hcp => isNoncharacter_program_denotation cp hcp,
   fun b0 b1 b2 b3 => hex4At_program_denotation b0 b1 b2 b3⟩

/-- The two shipped sink error-writer slices denote their source bodies over
the externally supplied x86-64 C layout of `LoadsError`: each writes the three
scalar fields at offsets 0, 4, and 8 and returns its walk status. -/
theorem sinkWalkSourceRefinement :
    (∀ (reason offset : Nat), reason < 2 ^ 32 → offset < 2 ^ 64 →
      ∃ v st, call sinkWalkProgram ExternOracle.never 100 0
          [.singlePtr walkErrPtr loadsErrorTy,
           .scalar (.int true 32 reason),
           .scalar (.int false 64 offset)]
          walkErrStartState = .ok v st ∧
        v = .scalar (.int true 32 1) ∧
        st = { initialState with heap := walkErrHeap 1 reason offset }) ∧
    (∀ (reason offset : Nat), reason < 2 ^ 32 → offset < 2 ^ 64 →
      ∃ v st, call sinkWalkProgram ExternOracle.never 100 1
          [.singlePtr walkErrPtr loadsErrorTy,
           .scalar (.int true 32 reason),
           .scalar (.int false 64 offset)]
          walkErrStartState = .ok v st ∧
        v = .scalar (.int true 32 2) ∧
        st = { initialState with heap := walkErrHeap 2 reason offset }) :=
  ⟨walkInvalid_program_denotation, walkLimit_program_denotation⟩

/-- The two shipped parser error-flow slices denote their source bodies over
the externally supplied plain-struct field layouts of `Refusal` and `Parser`:
each writes the verdict record and returns `error.Refused`. -/
theorem parserErrorFlowSourceRefinement :
    (∀ (reason offset : Nat), reason < 2 ^ 32 → offset < 2 ^ 64 →
      ∃ v st, call fusedErrorProgram ExternOracle.never 100 0
          [.singlePtr parserPtr parserTy,
           .scalar (.int true 32 reason),
           .scalar (.int false 64 offset)]
          parserStartState = .ok v st ∧
        v = .err scanErrorTy refusedCode ∧
        st = { initialState with heap := parserFailHeap 0 reason offset }) ∧
    (∀ (offset : Nat), offset < 2 ^ 64 →
      ∃ v st, call fusedErrorProgram ExternOracle.never 100 1
          [.singlePtr parserPtr parserTy,
           .scalar (.int false 64 offset)]
          parserStartState = .ok v st ∧
        v = .err scanErrorTy refusedCode ∧
        st = { initialState with heap := parserFailHeap 1 18 offset }) :=
  ⟨fun reason offset hr ho => parserFail_program_denotation reason offset hr ho,
   fun offset ho => parserFailDepth_program_denotation offset ho⟩

/-- The shipped `sink.neLit` slice denotes its source body over the initialized
eight-byte document buffer and eight-byte `ei` target, for `ln < 8`: it returns
whether the literal matched and writes the differing offset on refusal. -/
theorem neLitSourceRefinement (qbytes : Nat → UInt8) (n lit ln : Nat)
    (hn : n < 2 ^ 64) (hlit : lit < 2 ^ 64) (hln8 : ln < 8) :
    ∃ v st, call neLitProgram ExternOracle.never 500 0
        [neLitQVal, .scalar (.int false 64 n), .scalar (.int false 64 lit),
         .scalar (.int false 32 ln), neLitEiVal]
        (neLitStartState qbytes) = .ok v st ∧
      v = .scalar (.bool (neLitModel qbytes n lit ln).1) ∧
      st = { initialState with heap :=
        match (neLitModel qbytes n lit ln).2 with
        | none => neLitStartHeap qbytes
        | some w => neLitHeapWith qbytes w } :=
  neLit_program_denotation qbytes n lit ln hn hlit hln8

/-- The shipped `specialMask` slice denotes the lane-wise mask over a 32-byte
block, with lane 0 as bit 0 of the returned `u32`. -/
theorem specialMaskSourceRefinement (v : Nat → UInt8) :
    ∃ out st,
      runRaw specialMaskProgram ExternOracle.never 64 [specialMaskArg v] =
        .ok out st ∧
      out = .scalar (.int false 32 (specialMaskModel v)) ∧
      st = initialState :=
  specialMask_program_denotation v

/-- The shipped `sink.hasNoncharByte` slice denotes its source body over an
initialized document buffer of `n` bytes: it scans 32-byte blocks through a
vector load and the remaining bytes scalar-wise for `0xB7` or `0xBF`. -/
theorem hasNoncharByteSourceRefinement (pbytes : Nat → UInt8) (n : Nat)
    (hbound : n + 32 < 2 ^ 64) :
    ∃ v st, call hasNoncharByteProgram ExternOracle.never (202 + n) 0
        [hovPVal, hovNVal n] (hovStartState pbytes n) = .ok v st ∧
      v = .scalar (.bool (hasNoncharByteModel pbytes n)) :=
  hasNoncharByte_program_denotation pbytes n hbound

/-- The shipped `sink.numGrammar` slice denotes its source body over an
initialized `n+16`-byte document buffer with `n+16 < 2^64`: it returns
acceptance or refusal and writes the offending index to the `u64` `errp`
target on refusal. -/
theorem numGrammarSourceRefinement (pbytes : Nat → UInt8) (n : Nat)
    (hbound : n + 16 < 2 ^ 64) :
    ∃ v st,
      call numGrammarProgram ExternOracle.never (numGrammarFuel n) 0
          [numGrammarPVal pbytes n, numGrammarNVal n, numGrammarErrpVal]
          (numGrammarStartState pbytes n) = .ok v st ∧
      v = .scalar (.bool (numGrammarModel pbytes n).1) ∧
      st = { initialState with heap :=
        match (numGrammarModel pbytes n).2 with
        | none => numGrammarStartHeap pbytes n
        | some w => numGrammarErrpHeapWith pbytes n w } :=
  numGrammar_program_denotation pbytes n hbound

/-- The shipped `sink.rejectOf` slice denotes the source switch over the
signed 32-bit argument bit pattern. -/
theorem rejectOfSourceRefinement (r : Nat) (hr : r < 2 ^ 32) :
    ∃ v st, runRaw rejectOfProgram ExternOracle.never 64
        [Val.scalar (.int true 32 r)] = .ok v st ∧
      v = .scalar (.int false 64 (rejectOfModel r)) :=
  rejectOf_program_denotation r hr

/-- The shipped `sink.utf8TailComplete` slice denotes the source trailing
continuation-byte scan and completeness test over an initialized `n`-byte
document. -/
theorem utf8TailCompleteSourceRefinement
    (pbytes : Nat → UInt8) (n : Nat) (hn : n < 2 ^ 64) :
    ∃ v st,
      call utf8TailCompleteProgram ExternOracle.never 512 0
          [utf8TailPVal, utf8TailNVal n]
          (utf8TailStartState pbytes n) = .ok v st ∧
        v = .scalar (.bool (utf8TailCompleteModel pbytes n)) :=
  utf8TailComplete_program_denotation pbytes n hn

/-- The shipped `isAscii` slice denotes the source block-vector and tail scan
over an initialized `n`-byte document with `n + 32 < 2^64`. -/
theorem isAsciiSourceRefinement (pbytes : Nat → UInt8) (n : Nat)
    (hbound : n + 32 < 2 ^ 64) :
    ∃ v st,
      call isAsciiProgram ExternOracle.never (300 + n) 0
          [isAsciiPVal, isAsciiNVal n]
          (isAsciiStartState pbytes n) = .ok v st ∧
        v = .scalar (.bool (isAsciiModel pbytes n)) :=
  isAscii_program_denotation pbytes n hbound

/-- The fused `shortUtf8` slice denotes strict UTF-8 validity over an
initialized `n`-byte document buffer with `n + 4 < 2^64`. -/
theorem shortUtf8SourceRefinement (pbytes : Nat → UInt8) (n : Nat)
    (hbound : n + 4 < 2 ^ 64) :
    ∃ v st,
      call shortUtf8Program ExternOracle.never (300 + n) 0
          [shortUtf8PVal, shortUtf8NVal n]
          (shortUtf8StartState pbytes n) = .ok v st ∧
        v = .scalar (.bool (shortUtf8Model pbytes n)) :=
  shortUtf8_program_denotation pbytes n hbound

/-- The bounded direct builder's self-contained leaf slices
(`python/src/zigolean_tiny_ext.zig:49-55,61-63`) encode to the same three Z0
leaf programs and denote the shared source predicates. The table-dependent
`isRunEnd`/`token_end` slices are not claimed here because the table
initializer is walled. -/
theorem tinyParserLeafSourceRefinement :
    (∀ (c : Nat), c < 2 ^ 8 →
      ∃ v st, runRaw isWsProgram ExternOracle.never 63
          [Val.scalar (.int false 8 c)] = .ok v st ∧
        v = .scalar (.bool (Zigolean.ParserProof.Core.isWsSpace c))) ∧
    (∀ (c : Nat), c < 2 ^ 8 →
      ∃ v st, runRaw isDigitProgram ExternOracle.never 63
          [Val.scalar (.int false 8 c)] = .ok v st ∧
        v = .scalar (.bool
          (Zigolean.ParserProof.ModelFused.isDigit (UInt8.ofNat c)))) ∧
    (∀ (cp : Nat), cp < 2 ^ 32 →
      ∃ v st, runRaw isNoncharacterProgram ExternOracle.never 32
          [Val.scalar (.int false 32 cp)] = .ok v st ∧
        v = .scalar (.bool (LeanLLVM.JSON.IsNoncharacter cp))) :=
  ⟨fun c hc => isWs_program_denotation c hc,
   fun c hc => isDigit_program_denotation c hc,
   fun cp hcp => isNoncharacter_program_denotation cp hcp⟩

/-- The retained walk's `isWs` and `walkInvalid`/`walkLimit` slices
(`python/src/zigolean_walk.zig:193-209`) denote the shared whitespace predicate
and the two refusal writers over the source-pinned `loads_error` record and an
externally supplied x86-64 C layout fact. -/
theorem walkLeafSourceRefinement :
    (∀ (c : Nat), c < 2 ^ 8 →
      ∃ v st, runRaw isWsProgram ExternOracle.never 63
          [Val.scalar (.int false 8 c)] = .ok v st ∧
        v = .scalar (.bool (Zigolean.ParserProof.Core.isWsSpace c))) ∧
    (∀ (reason offset : Nat), reason < 2 ^ 32 → offset < 2 ^ 64 →
      ∃ v st, call walkFileProgram ExternOracle.never 100 0
          [.singlePtr walkFilePtr walkFileLoadsErrorTy,
           .scalar (.int true 32 reason),
           .scalar (.int false 64 offset)]
          walkFileStartState = .ok v st ∧
        v = .scalar (.int true 32 1) ∧
        st = { initialState with heap := walkFileHeap 1 reason offset }) ∧
    (∀ (reason offset : Nat), reason < 2 ^ 32 → offset < 2 ^ 64 →
      ∃ v st, call walkFileProgram ExternOracle.never 100 1
          [.singlePtr walkFilePtr walkFileLoadsErrorTy,
           .scalar (.int true 32 reason),
           .scalar (.int false 64 offset)]
          walkFileStartState = .ok v st ∧
        v = .scalar (.int true 32 2) ∧
        st = { initialState with heap := walkFileHeap 2 reason offset }) :=
  ⟨fun c hc => isWs_program_denotation c hc,
   fun reason offset hr ho =>
     walkInvalidFile_program_denotation reason offset hr ho,
   fun reason offset hr ho =>
     walkLimitFile_program_denotation reason offset hr ho⟩

/-- One unencoded parser source slice and its exact blocking source form. -/
structure ParserSourceWall where
  symbol : String
  source : String
  lineAnchor : String
  blocker : String
  reason : String
deriving Repr, DecidableEq

/-- The parser entry and method slices outside the source subset, each with
the exact source anchor that blocks encoding or Z0 denotation. -/
def parserSourceWalls : List ParserSourceWall :=
  [ ⟨"Parser.skipWs", "python/src/zigolean_fused_ext.zig",
      "inline fn skipWs(self: *Parser) void {", "methodReceiver",
      "method receiver, pointer-valued field reads (doc) and short-circuit boolean are not modeled"⟩,
    ⟨"Parser.run", "python/src/zigolean_fused_ext.zig",
      "fn run(self: *Parser) ScanError!void {", "errorSetUnionSource",
      "method calls, try, error-union return and pointer-valued field reads are not modeled"⟩,
    ⟨"Parser.parseValueHere", "python/src/zigolean_fused_ext.zig",
      "inline fn parseValueHere(self: *Parser, depth: u64) ScanError!void {", "methodReceiver",
      "method receiver, pointer-valued field reads, switch statement and try are not modeled"⟩,
    ⟨"Parser.parseArray", "python/src/zigolean_fused_ext.zig",
      "fn parseArray(self: *Parser, depth: u64) ScanError!void {", "methodReceiver",
      "method receiver, sink method calls, try and pointer-valued field reads are not modeled"⟩,
    ⟨"Parser.parseObject", "python/src/zigolean_fused_ext.zig",
      "fn parseObject(self: *Parser, depth: u64) ScanError!void {", "methodReceiver",
      "method receiver, sink method calls, try and pointer-valued field reads are not modeled"⟩,
    ⟨"Parser.policyCheck", "python/src/zigolean_fused_ext.zig",
      "fn policyCheck(self: *Parser, body_start: u64, close: u64, body_high: bool) ScanError!void {", "externBoundary",
      "method receiver, extern call and error unions are not modeled"⟩,
    ⟨"Parser.codeBuf", "python/src/zigolean_fused_ext.zig",
      "fn codeBuf(self: *Parser, need: usize) Fail![]u32 {", "errorSetUnionSource",
      "method receiver, method call, @sizeOf, @alignCast and slice return are not modeled"⟩,
    ⟨"Parser.findClose", "python/src/zigolean_fused_ext.zig",
      "fn findClose(self: *Parser, base0: u64, mask0: u32, pos0: u64) ScanError!u64 {", "builtinUnsupported",
      "method receiver, continue and compound &= assignment are not modeled"⟩,
    ⟨"Parser.tailClose", "python/src/zigolean_fused_ext.zig",
      "fn tailClose(self: *Parser, start: u64) ScanError!u64 {", "methodReceiver",
      "method receiver, pointer-valued field reads, continue and self.fail calls are not modeled"⟩,
    ⟨"Parser.parseString", "python/src/zigolean_fused_ext.zig",
      "inline fn parseString(self: *Parser, comptime cache_keys: bool) ScanError!void {", "comptimeType",
      "comptime value parameter, switch, catch, orelse, slices and optional pointers are not modeled"⟩,
    ⟨"Parser.parseLiteral", "python/src/zigolean_fused_ext.zig",
      "inline fn parseLiteral(self: *Parser) ScanError!void {", "methodReceiver",
      "method receiver, try, local record return and sink method call are not modeled"⟩,
    ⟨"Parser.literalAt", "python/src/zigolean_fused_ext.zig",
      "inline fn literalAt(", "simdVector",
      "pointer-typed documented receiver, switch expression and comptime literal tables are not modeled"⟩,
    ⟨"Parser.literalWord", "python/src/zigolean_fused_ext.zig",
      "inline fn literalWord(", "comptimeType",
      "comptime slice/u64 parameters, inline for, self.fail calls and error unions are not modeled"⟩,
    ⟨"Parser.parseLiteralRun", "python/src/zigolean_fused_ext.zig",
      "fn parseLiteralRun(self: *Parser) ScanError!void {", "methodReceiver",
      "method receiver, errdefer, try, pointer stores and sink methods are not modeled"⟩,
    ⟨"Parser.parseNumber", "python/src/zigolean_fused_ext.zig",
      "inline fn parseNumber(self: *Parser) ScanError!void {", "floatFormat",
      "method receiver, pointer-valued field reads, break, try, std.math, @floatFromInt, f64 arithmetic and f64/table literals are not modeled"⟩,
    ⟨"validUtf8", "python/src/zigolean_fused_ext.zig",
      "fn validUtf8(doc: [*]const u8, n: u64) Fail!bool {", "externBoundary",
      "defer, optional pointer, malloc/free, @memset, @memcpy, extern call and error unions are not modeled"⟩,
    ⟨"materializeInner", "python/src/zigolean_fused_ext.zig",
      "fn materializeInner(doc: [*]const u8, n: u64, out: *sink.Outcome) Fail!?*PyObject {", "pointerFieldWrite",
      "scalar pointer-field writes are encoded, but optional/error unions, catch, switch, defer, extern calls and sink initialization are not modeled"⟩,
    ⟨"materialize", "python/src/zigolean_fused_ext.zig",
      "fn materialize(doc: [*]const u8, n: u64, out: *sink.Outcome) callconv(.c) ?*PyObject {", "externBoundary",
      "C calling convention, exported ABI, optional pointer and catch are outside the source subset"⟩,
    ⟨"sink.ensureEntryTable", "python/src/zigolean_sink.zig",
      "fn ensureEntryTable() void {", "atomicAccess",
      "atomic load/store and the extern entry-table fill are not modeled"⟩,
    ⟨"sink.Ctx", "python/src/zigolean_sink.zig",
      "fn Ctx(comptime S: type) type {", "comptimeType",
      "comptime type parameters and type-returning containers are not modeled"⟩,
    ⟨"sink.sinkFail", "python/src/zigolean_sink.zig",
      "inline fn sinkFail(c: anytype, e: Fail) c_int {", "anytypeParam",
      "anytype parameters and sink-error pointer writes are not modeled"⟩,
    ⟨"sink.valueAtToken", "python/src/zigolean_sink.zig",
      "inline fn valueAtToken(", "jsonSurfaceErrorFlow",
      "anytype receiver, context fields, catch/error unions, sink calls and recursion are not modeled"⟩,
    ⟨"sink.materialize", "python/src/zigolean_sink.zig",
      "pub fn materialize(doc: [*]const u8, n: u64, out: *Outcome) Fail!?*PyObject {", "pointerFieldWrite",
      "exported adapter wrapper, error/optional unions and catch are not modeled (scalar pointer-field writes are encoded)"⟩,
    ⟨"sink.materializeWith", "python/src/zigolean_sink.zig",
      "pub fn materializeWith(comptime S: type, doc: [*]const u8, n: u64, out: *Outcome) Fail!?*PyObject {", "comptimeType",
      "comptime type parameters, anytype sink methods, catch/error unions, extern calls and allocator/optional forms are not modeled"⟩,
    ⟨"sink.walkBody", "python/src/zigolean_sink.zig",
      "inline fn walkBody(", "jsonSurfaceErrorFlow",
      "anytype/comptime parameters, extern calls, try/catch error unions and pointer-valued field operations are not modeled"⟩,
    ⟨"sink.stringValueAt", "python/src/zigolean_sink.zig",
      "inline fn stringValueAt(", "methodReceiver",
      "context receiver fields, sink method calls and pointer/cursor operations are not modeled"⟩,
    ⟨"sink.parseValueAt", "python/src/zigolean_sink.zig",
      "fn parseValueAt(comptime empty: bool, comptime policy: bool, c: anytype, depth: u64) c_int {", "anytypeParam",
      "comptime bool parameters, anytype receiver, pointer-valued field reads, catch/error unions and recursion are not modeled"⟩,
    ⟨"sink.objectLoop", "python/src/zigolean_sink.zig",
      "fn objectLoop(comptime empty: bool, comptime policy: bool, c: anytype, depth: u64) c_int {", "anytypeParam",
      "comptime bool parameters, anytype receiver, pointer-valued field reads, catch/error unions and recursion are not modeled"⟩,
    ⟨"sink.arrayLoop", "python/src/zigolean_sink.zig",
      "fn arrayLoop(comptime empty: bool, comptime policy: bool, c: anytype, depth: u64) c_int {", "anytypeParam",
      "comptime bool parameters, anytype receiver, pointer-valued field reads, catch/error unions and recursion are not modeled"⟩,
    ⟨"sink.scalarAt", "python/src/zigolean_sink.zig",
      "inline fn scalarAt(", "jsonSurfaceErrorFlow",
      "anytype receiver, context fields, catch/error unions, sink calls and helper calls are not modeled"⟩,
    ⟨"sink.walk", "python/src/zigolean_sink.zig",
      "fn walk(", "externBoundary",
      "extern calls, pointer/slice state, error unions and sink calls are not modeled"⟩ ]

/-- The parser wall is non-empty and lists the 31 shipped parser-path slices
named here. -/
theorem parserSourceWalls_nonempty : parserSourceWalls.length > 0 := by
  decide

theorem parserSourceWalls_count : parserSourceWalls.length = 31 := by
  decide

-- Every parser wall anchor occurs verbatim in its working file.
#eval do
  for w in parserSourceWalls do
    let src ← IO.FS.readFile w.source
    if w.lineAnchor.length == 0 || (src.splitOn w.lineAnchor).length ≤ 1 then
      throw (IO.userError s!"Parser source wall anchor missing: {w.source} :: {w.lineAnchor}")
  IO.println s!"Parser source walls: {parserSourceWalls.length} slices, all anchors present"

end Zigolean.ParserProof.FusedRefinement
