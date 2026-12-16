/-
Source-encoded shipped `Parser.findClose` slice
(`python/src/zigolean_fused_ext.zig:475-521`).

The slice's exact source text and digest are pinned in `Encoded.lean`
(`findCloseFusedSourceText`), and the build-time `#guard` below checks that the
measured extended parser and source encoder produce the recorded Z0 program.
The body scans the 32-byte block mask, clears consumed special positions,
loads the next block through `specialMask`, and delegates a short tail to
`Parser.tailClose`. The slice is source-pinned and encoded to Z0 here; the
mask/block-loop denotation theorem remains an explicit open wall. The wall row
is retained in `SourceParser.lean`.
-/
import Zigolean.Theory.ZigSubset.SourceClosure.Encoded
import Zigolean.Theory.ZigSubset.SourceClosure.ParserHeap
import Zigolean.Theory.ZigSubset.SourceClosure.SpecialMask
import Zigolean.Theory.ZigSubset.SourceClosure.TailClose

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zigolean.Theory.ZigSubset.SourceClosure

open Zigolean.Theory.ZigSubset
open Zigolean.Theory.ZigSubset.SourceClosure

private abbrev fcSpan : Span := ⟨0, 100⟩

def findCloseCtx : EncCtx :=
  { tables := [],
    types := [("Parser", parserTy), ("Refusal", refusalTy),
      ("ScanError", scanErrorTy)],
    globals := tailCloseGlobals,
    errorNames := errorNameTable,
    errorSets :=
      [("ScanError", errorNameTable),
       ("Fail", [("PyError", 0), ("NoMemory", 1), ("BadTape", 2)])],
    layout := parserErrorLayout,
    baseFuncs := [failFunc, tailCloseFunc, specialMaskId2Func],
    funcSigs :=
      [("tailClose", 1, [parserPtrTy, Ty.u64], tailCloseRetTy),
       ("specialMask", 2, [.vector 32 Ty.u8], Ty.u32)],
    spans := { fnSpan := fcSpan, paramSpan := fcSpan, exprSpan := fcSpan,
               topExprSpan := fcSpan, stmtSpan := fcSpan, blockSpan := fcSpan } }

private def fcParserTy : Ty :=
  Ty.ptr false (Ty.strct "Parser" false
    [("doc", Ty.manyPtr true (Ty.int false 8)),
     ("n", Ty.int false 64), ("i", Ty.int false 64),
     ("snk", Ty.ptr false (Ty.opaque)), ("saw_high", Ty.bool),
     ("refusal",
       Ty.strct "Refusal" false
         [("reason", Ty.int true 32), ("offset", Ty.int false 64),
          ("depth", Ty.bool)]),
     ("cache_on", Ty.bool)])

def findCloseFunc : Func :=
  { span := fcSpan,
    id := 3,
    params :=
      [{ span := fcSpan, id := 0, ty := fcParserTy },
       { span := fcSpan, id := 1, ty := Ty.int false 64 },
       { span := fcSpan, id := 2, ty := Ty.int false 32 },
       { span := fcSpan, id := 3, ty := Ty.int false 64 }],
    ret := Ty.errorUnion [0, 1, 2, 3] (Ty.int false 64),
    body := Stmt.decl fcSpan (Zigolean.Core.Mutability.const) 4
      (Ty.manyPtr true (Ty.int false 8))
      (Expr.field fcSpan (Ty.manyPtr true (Ty.int false 8))
        (Expr.local fcSpan 0 fcParserTy) "doc")
      (Stmt.decl fcSpan (Zigolean.Core.Mutability.const) 5 (Ty.int false 64)
        (Expr.field fcSpan (Ty.int false 64)
          (Expr.local fcSpan 0 fcParserTy) "n")
        (Stmt.decl fcSpan (Zigolean.Core.Mutability.var) 6 (Ty.int false 64)
          (Expr.local fcSpan 1 (Ty.int false 64))
          (Stmt.decl fcSpan (Zigolean.Core.Mutability.var) 7 (Ty.int false 32)
            (Expr.local fcSpan 2 (Ty.int false 32))
            (Stmt.decl fcSpan (Zigolean.Core.Mutability.var) 8 (Ty.int false 64)
              (Expr.local fcSpan 3 (Ty.int false 64))
              (Stmt.seq fcSpan
                (Stmt.while fcSpan (Expr.boolLit fcSpan true) none
                  (Stmt.decl fcSpan (Zigolean.Core.Mutability.const) 9 (Ty.int false 8)
                    (Expr.index fcSpan (Ty.int false 8)
                      (Expr.local fcSpan 4 (Ty.manyPtr true (Ty.int false 8)))
                      (Expr.cast fcSpan (CastKind.intCast) (Ty.int false 64)
                        (Expr.local fcSpan 8 (Ty.int false 64))))
                    (Stmt.seq fcSpan
                      (Stmt.ite fcSpan
                        (Expr.binop fcSpan Ty.bool (BinOp.eq)
                          (Expr.local fcSpan 9 (Ty.int false 8))
                          (Expr.intLit fcSpan (Ty.int false 8) 34))
                        (Stmt.ret fcSpan (Expr.local fcSpan 8 (Ty.int false 64)))
                        (Stmt.skip fcSpan))
                      (Stmt.decl fcSpan (Zigolean.Core.Mutability.var) 10 Ty.bool
                        (Expr.boolLit fcSpan false)
                        (Stmt.seq fcSpan
                          (Stmt.ite fcSpan
                            (Expr.binop fcSpan Ty.bool (BinOp.eq)
                              (Expr.local fcSpan 9 (Ty.int false 8))
                              (Expr.intLit fcSpan (Ty.int false 8) 92))
                            (Stmt.decl fcSpan (Zigolean.Core.Mutability.const) 11
                              (Ty.int false 64)
                              (Expr.binop fcSpan (Ty.int false 64) (BinOp.add)
                                (Expr.local fcSpan 8 (Ty.int false 64))
                                (Expr.intLit fcSpan (Ty.int false 64) 2))
                              (Stmt.seq fcSpan
                                (Stmt.ite fcSpan
                                  (Expr.binop fcSpan Ty.bool (BinOp.ge)
                                    (Expr.local fcSpan 11 (Ty.int false 64))
                                    (Expr.binop fcSpan (Ty.int false 64) (BinOp.add)
                                      (Expr.local fcSpan 6 (Ty.int false 64))
                                      (Expr.intLit fcSpan (Ty.int false 64) 32)))
                                  (Stmt.seq fcSpan
                                    (Stmt.assign fcSpan 6
                                      (Expr.local fcSpan 11 (Ty.int false 64)))
                                    (Stmt.seq fcSpan
                                      (Stmt.assign fcSpan 10 (Expr.boolLit fcSpan true))
                                      (Stmt.skip fcSpan)))
                                  (Stmt.decl fcSpan (Zigolean.Core.Mutability.const) 12
                                    (Ty.int false 5)
                                    (Expr.cast fcSpan (CastKind.intCast) (Ty.int false 5)
                                      (Expr.binop fcSpan (Ty.int false 64) (BinOp.sub)
                                        (Expr.local fcSpan 11 (Ty.int false 64))
                                        (Expr.local fcSpan 6 (Ty.int false 64))))
                                    (Stmt.seq fcSpan
                                      (Stmt.assign fcSpan 7
                                        (Expr.binop fcSpan (Ty.int false 32) (BinOp.bitAnd)
                                          (Expr.local fcSpan 7 (Ty.int false 32))
                                          (Expr.unop fcSpan (Ty.int false 32) (UnOp.bitNot)
                                            (Expr.binop fcSpan (Ty.int false 32) (BinOp.sub)
                                              (Expr.binop fcSpan (Ty.int false 32) (BinOp.shl)
                                                (Expr.cast fcSpan (CastKind.ascribe)
                                                  (Ty.int false 32)
                                                  (Expr.intLit fcSpan (Ty.int false 32) 1))
                                                (Expr.cast fcSpan (CastKind.ascribe)
                                                  (Ty.int false 32)
                                                  (Expr.local fcSpan 12 (Ty.int false 5))))
                                              (Expr.intLit fcSpan (Ty.int false 32) 1)))))
                                      (Stmt.skip fcSpan))))
                                (Stmt.skip fcSpan)))
                            (Stmt.seq fcSpan
                              (Stmt.assign fcSpan 7
                                (Expr.binop fcSpan (Ty.int false 32) (BinOp.bitAnd)
                                  (Expr.local fcSpan 7 (Ty.int false 32))
                                  (Expr.binop fcSpan (Ty.int false 32) (BinOp.sub)
                                    (Expr.local fcSpan 7 (Ty.int false 32))
                                    (Expr.intLit fcSpan (Ty.int false 32) 1))))
                              (Stmt.skip fcSpan)))
                          (Stmt.seq fcSpan
                            (Stmt.ite fcSpan
                              (Expr.binop fcSpan Ty.bool (BinOp.and)
                                (Expr.unop fcSpan Ty.bool (UnOp.not)
                                  (Expr.local fcSpan 10 Ty.bool))
                                (Expr.binop fcSpan Ty.bool (BinOp.ne)
                                  (Expr.local fcSpan 7 (Ty.int false 32))
                                  (Expr.intLit fcSpan (Ty.int false 32) 0)))
                              (Stmt.seq fcSpan
                                (Stmt.assign fcSpan 8
                                  (Expr.binop fcSpan (Ty.int false 64) (BinOp.add)
                                    (Expr.local fcSpan 6 (Ty.int false 64))
                                    (Expr.cast fcSpan (CastKind.ascribe)
                                      (Ty.int false 64)
                                      (Expr.builtin fcSpan (Ty.int false 32) (Builtin.ctz)
                                        [Expr.local fcSpan 7 (Ty.int false 32)]))))
                                (Stmt.cont fcSpan))
                              (Stmt.skip fcSpan))
                            (Stmt.seq fcSpan
                              (Stmt.ite fcSpan
                                (Expr.local fcSpan 10 Ty.bool)
                                (Stmt.seq fcSpan
                                  (Stmt.ite fcSpan
                                    (Expr.binop fcSpan Ty.bool (BinOp.gt)
                                      (Expr.binop fcSpan (Ty.int false 64) (BinOp.add)
                                        (Expr.local fcSpan 6 (Ty.int false 64))
                                        (Expr.intLit fcSpan (Ty.int false 64) 32))
                                      (Expr.local fcSpan 5 (Ty.int false 64)))
                                    (Stmt.ret fcSpan
                                      (Expr.call fcSpan 1
                                        (Ty.errorUnion [0, 1, 2, 3] (Ty.int false 64))
                                        [Expr.local fcSpan 0 fcParserTy,
                                         Expr.local fcSpan 6 (Ty.int false 64)]))
                                    (Stmt.skip fcSpan))
                                  (Stmt.skip fcSpan))
                                (Stmt.seq fcSpan
                                  (Stmt.assign fcSpan 6
                                    (Expr.binop fcSpan (Ty.int false 64) (BinOp.add)
                                      (Expr.local fcSpan 6 (Ty.int false 64))
                                      (Expr.intLit fcSpan (Ty.int false 64) 32)))
                                  (Stmt.seq fcSpan
                                    (Stmt.ite fcSpan
                                      (Expr.binop fcSpan Ty.bool (BinOp.gt)
                                        (Expr.binop fcSpan (Ty.int false 64) (BinOp.add)
                                          (Expr.local fcSpan 6 (Ty.int false 64))
                                          (Expr.intLit fcSpan (Ty.int false 64) 32))
                                        (Expr.local fcSpan 5 (Ty.int false 64)))
                                      (Stmt.ret fcSpan
                                        (Expr.call fcSpan 1
                                          (Ty.errorUnion [0, 1, 2, 3] (Ty.int false 64))
                                          [Expr.local fcSpan 0 fcParserTy,
                                           Expr.local fcSpan 6 (Ty.int false 64)]))
                                      (Stmt.skip fcSpan))
                                    (Stmt.skip fcSpan))))
                              (Stmt.decl fcSpan (Zigolean.Core.Mutability.const) 11
                                  (Ty.manyPtr true (Ty.int false 8))
                                  (Expr.binop fcSpan (Ty.manyPtr true (Ty.int false 8))
                                    (BinOp.add)
                                    (Expr.local fcSpan 4 (Ty.manyPtr true (Ty.int false 8)))
                                    (Expr.cast fcSpan (CastKind.ascribe) (Ty.int false 64)
                                      (Expr.cast fcSpan (CastKind.intCast)
                                        (Ty.int false 64)
                                        (Expr.local fcSpan 6 (Ty.int false 64)))))
                                  (Stmt.seq fcSpan
                                    (Stmt.assign fcSpan 7
                                      (Expr.call fcSpan 2 (Ty.int false 32)
                                        [Expr.deref fcSpan
                                          (Ty.vector 32 (Ty.int false 8))
                                          (Expr.cast fcSpan (CastKind.ascribe)
                                            (Ty.ptr true (Ty.vector 32 (Ty.int false 8)))
                                            (Expr.cast fcSpan (CastKind.ptrCast)
                                              (Ty.ptr true (Ty.vector 32 (Ty.int false 8)))
                                              (Expr.local fcSpan 11
                                                (Ty.manyPtr true (Ty.int false 8)))))]))
                                    (Stmt.seq fcSpan
                                      (Stmt.while fcSpan
                                        (Expr.binop fcSpan Ty.bool (BinOp.eq)
                                          (Expr.local fcSpan 7 (Ty.int false 32))
                                          (Expr.intLit fcSpan (Ty.int false 32) 0))
                                        none
                                        (Stmt.seq fcSpan
                                          (Stmt.assign fcSpan 6
                                            (Expr.binop fcSpan (Ty.int false 64) (BinOp.add)
                                              (Expr.local fcSpan 6 (Ty.int false 64))
                                              (Expr.intLit fcSpan (Ty.int false 64) 32)))
                                          (Stmt.seq fcSpan
                                            (Stmt.ite fcSpan
                                              (Expr.binop fcSpan Ty.bool (BinOp.gt)
                                                (Expr.binop fcSpan (Ty.int false 64) (BinOp.add)
                                                  (Expr.local fcSpan 6 (Ty.int false 64))
                                                  (Expr.intLit fcSpan (Ty.int false 64) 32))
                                                (Expr.local fcSpan 5 (Ty.int false 64)))
                                              (Stmt.ret fcSpan
                                                (Expr.call fcSpan 1
                                                  (Ty.errorUnion [0, 1, 2, 3]
                                                    (Ty.int false 64))
                                                  [Expr.local fcSpan 0 fcParserTy,
                                                   Expr.local fcSpan 6 (Ty.int false 64)]))
                                              (Stmt.skip fcSpan))
                                            (Stmt.decl fcSpan
                                              (Zigolean.Core.Mutability.const) 12
                                              (Ty.manyPtr true (Ty.int false 8))
                                              (Expr.binop fcSpan
                                                (Ty.manyPtr true (Ty.int false 8))
                                                (BinOp.add)
                                                (Expr.local fcSpan 4
                                                  (Ty.manyPtr true (Ty.int false 8)))
                                                (Expr.cast fcSpan (CastKind.ascribe)
                                                  (Ty.int false 64)
                                                  (Expr.cast fcSpan (CastKind.intCast)
                                                    (Ty.int false 64)
                                                    (Expr.local fcSpan 6
                                                      (Ty.int false 64)))))
                                              (Stmt.seq fcSpan
                                                (Stmt.assign fcSpan 7
                                                  (Expr.call fcSpan 2 (Ty.int false 32)
                                                    [Expr.deref fcSpan
                                                      (Ty.vector 32 (Ty.int false 8))
                                                      (Expr.cast fcSpan (CastKind.ascribe)
                                                        (Ty.ptr true
                                                          (Ty.vector 32 (Ty.int false 8)))
                                                        (Expr.cast fcSpan (CastKind.ptrCast)
                                                          (Ty.ptr true
                                                            (Ty.vector 32 (Ty.int false 8)))
                                                          (Expr.local fcSpan 12
                                                            (Ty.manyPtr true
                                                              (Ty.int false 8)))))]))
                                                (Stmt.skip fcSpan))))))
                                      (Stmt.seq fcSpan
                                        (Stmt.assign fcSpan 8
                                          (Expr.binop fcSpan (Ty.int false 64) (BinOp.add)
                                            (Expr.local fcSpan 6 (Ty.int false 64))
                                            (Expr.cast fcSpan (CastKind.ascribe)
                                              (Ty.int false 64)
                                              (Expr.builtin fcSpan (Ty.int false 32)
                                                (Builtin.ctz)
                                                [Expr.local fcSpan 7 (Ty.int false 32)]))))
                                        (Stmt.skip fcSpan))))))))))))
                (Stmt.skip fcSpan)))))) }

def findCloseProgram : Program :=
  { funcs := [failFunc, tailCloseFunc, specialMaskId2Func, findCloseFunc],
    externs := [], asserts := [], entry := 3,
    layout := parserErrorLayout,
    globals := tailCloseGlobals,
    tables := [] }

#guard (match encodeSourceExt? findCloseCtx findCloseFusedSourceText with
  | some p =>
      p.funcs == findCloseProgram.funcs &&
      p.entry == findCloseProgram.entry &&
      p.layout == findCloseProgram.layout &&
      p.globals == findCloseProgram.globals &&
      p.externs == findCloseProgram.externs &&
      p.tables == findCloseProgram.tables &&
      p.asserts.isEmpty
  | none => false)

end Zigolean.Theory.ZigSubset.SourceClosure
