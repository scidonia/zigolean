/-
Build-time scenarios for the record-unit elaborator.

Each scenario drives `elaborateNode : Surface.Module → Except NodeError
NodeModule` on a parsed record unit and asserts the whole result: the exact
node core of every admitted fixture, or the exact `NodeError` kind and span of
every rejected form. Rejection spans are derived from the source's own bytes
with `findToken?`.
-/

import Zigolean.Surface.Parser
import Zigolean.Surface.Fixtures
import Zigolean.Surface.Contract
import Zigolean.Elab.Node
import Zigolean.Elab.Basic

namespace Zigolean.Elab.NodeTests

open Zigolean.Surface
open Zigolean.Elab.Node

/-- The parsed module of a source, or the empty module when it is rejected. -/
def parsedModule (src : String) : Surface.Module :=
  match Surface.parse src with
  | .ok m => m
  | .error _ => { funcs := #[], span := ⟨0, 0⟩ }

/-- The node elaboration result of a source. -/
def elabResult (src : String) : Except NodeError NodeModule :=
  match Surface.parse src with
  | .ok m => elaborateNode m
  | .error _ => .error { span := ⟨0, 0⟩, kind := .notRecordUnit }

/-- The node rejection of a source, or `none` when it is accepted. -/
def errOf? (src : String) : Option NodeError :=
  match elabResult src with
  | .error e => some e
  | .ok _ => none

/-- The accepted node core of a source, or `none` when it is rejected. -/
def okResult? (src : String) : Option NodeModule :=
  match elabResult src with
  | .ok m => some m
  | .error _ => none

/-- The expected rejection whose span starts at the first occurrence of
`needle` and covers `len` bytes from there. -/
def expectedAt (src needle : String) (len : Nat) (kind : NodeErrorKind) :
    Option NodeError :=
  (findToken? src needle).map fun o => { span := ⟨o, o + len⟩, kind := kind }

/-- The expected rejection spanning exactly the found needle. -/
def expectedToken (src needle : String) (kind : NodeErrorKind) : Option NodeError :=
  expectedAt src needle needle.length kind

/-- The expected rejection whose span starts `off` bytes past the first
occurrence of `needle` and covers `len` bytes. -/
def expectedAfter (src needle : String) (off len : Nat) (kind : NodeErrorKind) :
    Option NodeError :=
  (findToken? src needle).map fun o =>
    { span := ⟨o + off, o + off + len⟩, kind := kind }

/-- The expected rejection at the source's final byte, its closing brace. -/
def expectedClosing (src : String) (kind : NodeErrorKind) : Option NodeError :=
  some { span := ⟨src.length - 1, src.length⟩, kind := kind }

/-- A complete record unit with the given function text. -/
def recordUnit (body : String) : String := Fixtures.recordHeader ++ "\n\n" ++ body

/-- The record declaration of a parsed record unit. -/
def recordOf (src : String) : Surface.RecordDecl :=
  match (parsedModule src).nodeUnit with
  | some u => u.record
  | none => { name := "", nameSpan := ⟨0, 0⟩, fields := #[], span := ⟨0, 0⟩ }

/-- A directly constructed record unit whose body binds a reserved spelling:
the parser refuses such a name, so this exercises the elaborator's redundant
guard for a directly constructed `Module`. -/
def reservedBindingBody : Surface.Block :=
  Surface.Block.mk #[
    Surface.Stmt.letConst ⟨10, 20⟩ "u32" none (Surface.Expr.intLit ⟨0, 0⟩ 0),
    Surface.Stmt.ret ⟨30, 40⟩ (Surface.Expr.intLit ⟨0, 0⟩ 0) ] ⟨0, 50⟩

def reservedBindingModule : Surface.Module :=
  { funcs := #[], span := ⟨0, 50⟩,
    nodeUnit := some ⟨recordOf Fixtures.nodePeek,
      ⟨"f", #[], .u32 ⟨0, 0⟩, reservedBindingBody, ⟨0, 50⟩⟩⟩ }

/-! ## Admitted fixtures elaborate to the exact node core -/

def expectedElab_nodeReverse : Zigolean.Elab.Node.NodeModule := ⟨⟨"Node", ⟨6, 10⟩, #[⟨"payload", ⟨29, 36⟩, Zigolean.Surface.Ty.u32 ⟨38, 41⟩, ⟨29, 41⟩⟩,
                          ⟨"next", ⟨43, 47⟩, Zigolean.Surface.Ty.nodeOptPtr ⟨49, 55⟩, ⟨43, 55⟩⟩], ⟨0, 58⟩⟩, ⟨⟨60, 320⟩, "reverse", [⟨⟨71, 83⟩, 0, Zigolean.Elab.Node.NodeTy.optPtr⟩], Zigolean.Elab.Node.NodeTy.optPtr, Zigolean.Elab.Node.NodeStmt.block
                      ⟨92, 320⟩
                      (Zigolean.Elab.Node.NodeStmt.decl
                        ⟨98, 122⟩
                        (Zigolean.Core.Mutability.var)
                        1
                        (Zigolean.Elab.Node.NodeTy.optPtr)
                        (Zigolean.Elab.Node.NodeExpr.nullLit ⟨117, 121⟩)
                        (Zigolean.Elab.Node.NodeStmt.decl
                          ⟨127, 151⟩
                          (Zigolean.Core.Mutability.var)
                          2
                          (Zigolean.Elab.Node.NodeTy.optPtr)
                          (Zigolean.Elab.Node.NodeExpr.local
                            ⟨146, 150⟩
                            0
                            (Zigolean.Elab.Node.NodeTy.optPtr))
                          (Zigolean.Elab.Node.NodeStmt.seq
                            ⟨156, 320⟩
                            (Zigolean.Elab.Node.NodeStmt.while
                              ⟨156, 301⟩
                              (Zigolean.Elab.Node.NodeExpr.cmp
                                ⟨163, 175⟩
                                (Zigolean.Core.CmpOp.ne)
                                (Zigolean.Elab.Node.NodeExpr.local
                                  ⟨163, 167⟩
                                  2
                                  (Zigolean.Elab.Node.NodeTy.optPtr))
                                (Zigolean.Elab.Node.NodeExpr.nullLit ⟨171, 175⟩))
                              (Zigolean.Elab.Node.NodeStmt.block
                                ⟨177, 301⟩
                                (Zigolean.Elab.Node.NodeStmt.decl
                                  ⟨187, 204⟩
                                  (Zigolean.Core.Mutability.const)
                                  3
                                  (Zigolean.Elab.Node.NodeTy.ptr)
                                  (Zigolean.Elab.Node.NodeExpr.unwrap
                                    ⟨197, 203⟩
                                    (Zigolean.Elab.Node.NodeExpr.local
                                      ⟨197, 201⟩
                                      2
                                      (Zigolean.Elab.Node.NodeTy.optPtr)))
                                  (Zigolean.Elab.Node.NodeStmt.decl
                                    ⟨213, 233⟩
                                    (Zigolean.Core.Mutability.const)
                                    4
                                    (Zigolean.Elab.Node.NodeTy.optPtr)
                                    (Zigolean.Elab.Node.NodeExpr.field
                                      ⟨226, 232⟩
                                      (Zigolean.Elab.Node.NodeExpr.local
                                        ⟨226, 227⟩
                                        3
                                        (Zigolean.Elab.Node.NodeTy.ptr))
                                      (Zigolean.Surface.NodeField.next))
                                    (Zigolean.Elab.Node.NodeStmt.seq
                                      ⟨242, 301⟩
                                      (Zigolean.Elab.Node.NodeStmt.fieldStore
                                        ⟨242, 256⟩
                                        (Zigolean.Elab.Node.NodeExpr.local
                                          ⟨242, 243⟩
                                          3
                                          (Zigolean.Elab.Node.NodeTy.ptr))
                                        (Zigolean.Surface.NodeField.next)
                                        (Zigolean.Elab.Node.NodeExpr.local
                                          ⟨251, 255⟩
                                          1
                                          (Zigolean.Elab.Node.NodeTy.optPtr)))
                                      (Zigolean.Elab.Node.NodeStmt.seq
                                        ⟨265, 301⟩
                                        (Zigolean.Elab.Node.NodeStmt.assign
                                          ⟨265, 274⟩
                                          1
                                          (Zigolean.Elab.Node.NodeExpr.coerceOpt
                                            ⟨272, 273⟩
                                            (Zigolean.Elab.Node.NodeExpr.local
                                              ⟨272, 273⟩
                                              3
                                              (Zigolean.Elab.Node.NodeTy.ptr))))
                                        (Zigolean.Elab.Node.NodeStmt.seq
                                          ⟨283, 301⟩
                                          (Zigolean.Elab.Node.NodeStmt.assign
                                            ⟨283, 295⟩
                                            2
                                            (Zigolean.Elab.Node.NodeExpr.local
                                              ⟨290, 294⟩
                                              4
                                              (Zigolean.Elab.Node.NodeTy.optPtr)))
                                          (Zigolean.Elab.Node.NodeStmt.skip ⟨177, 301⟩))))))))
                            (Zigolean.Elab.Node.NodeStmt.seq
                              ⟨306, 320⟩
                              (Zigolean.Elab.Node.NodeStmt.ret
                                ⟨306, 318⟩
                                (Zigolean.Elab.Node.NodeExpr.local
                                  ⟨313, 317⟩
                                  1
                                  (Zigolean.Elab.Node.NodeTy.optPtr)))
                              (Zigolean.Elab.Node.NodeStmt.skip ⟨92, 320⟩)))))⟩, ⟨0, 320⟩⟩

def expectedElab_nodePeek : Zigolean.Elab.Node.NodeModule := ⟨⟨"Node", ⟨6, 10⟩, #[⟨"payload", ⟨29, 36⟩, Zigolean.Surface.Ty.u32 ⟨38, 41⟩, ⟨29, 41⟩⟩,
                          ⟨"next", ⟨43, 47⟩, Zigolean.Surface.Ty.nodeOptPtr ⟨49, 55⟩, ⟨43, 55⟩⟩], ⟨0, 58⟩⟩, ⟨⟨60, 103⟩, "peek", [⟨⟨68, 76⟩, 0, Zigolean.Elab.Node.NodeTy.ptr⟩], Zigolean.Elab.Node.NodeTy.u32, Zigolean.Elab.Node.NodeStmt.block
                      ⟨82, 103⟩
                      (Zigolean.Elab.Node.NodeStmt.seq
                        ⟨84, 103⟩
                        (Zigolean.Elab.Node.NodeStmt.ret
                          ⟨84, 101⟩
                          (Zigolean.Elab.Node.NodeExpr.field
                            ⟨91, 100⟩
                            (Zigolean.Elab.Node.NodeExpr.local
                              ⟨91, 92⟩
                              0
                              (Zigolean.Elab.Node.NodeTy.ptr))
                            (Zigolean.Surface.NodeField.payload)))
                        (Zigolean.Elab.Node.NodeStmt.skip ⟨82, 103⟩))⟩, ⟨0, 103⟩⟩

def expectedElab_nodeIsNull : Zigolean.Elab.Node.NodeModule := ⟨⟨"Node", ⟨6, 10⟩, #[⟨"payload", ⟨29, 36⟩, Zigolean.Surface.Ty.u32 ⟨38, 41⟩, ⟨29, 41⟩⟩,
                          ⟨"next", ⟨43, 47⟩, Zigolean.Surface.Ty.nodeOptPtr ⟨49, 55⟩, ⟨43, 55⟩⟩], ⟨0, 58⟩⟩, ⟨⟨60, 107⟩, "isNull", [⟨⟨70, 79⟩, 0, Zigolean.Elab.Node.NodeTy.optPtr⟩], Zigolean.Elab.Node.NodeTy.bool, Zigolean.Elab.Node.NodeStmt.block
                      ⟨86, 107⟩
                      (Zigolean.Elab.Node.NodeStmt.seq
                        ⟨88, 107⟩
                        (Zigolean.Elab.Node.NodeStmt.ret
                          ⟨88, 105⟩
                          (Zigolean.Elab.Node.NodeExpr.cmp
                            ⟨95, 104⟩
                            (Zigolean.Core.CmpOp.eq)
                            (Zigolean.Elab.Node.NodeExpr.local
                              ⟨95, 96⟩
                              0
                              (Zigolean.Elab.Node.NodeTy.optPtr))
                            (Zigolean.Elab.Node.NodeExpr.nullLit ⟨100, 104⟩)))
                        (Zigolean.Elab.Node.NodeStmt.skip ⟨86, 107⟩))⟩, ⟨0, 107⟩⟩

def expectedElab_nodeSetPayload : Zigolean.Elab.Node.NodeModule := ⟨⟨"Node", ⟨6, 10⟩, #[⟨"payload", ⟨29, 36⟩, Zigolean.Surface.Ty.u32 ⟨38, 41⟩, ⟨29, 41⟩⟩,
                          ⟨"next", ⟨43, 47⟩, Zigolean.Surface.Ty.nodeOptPtr ⟨49, 55⟩, ⟨43, 55⟩⟩], ⟨0, 58⟩⟩, ⟨⟨60, 132⟩, "setPayload", [⟨⟨74, 82⟩, 0, Zigolean.Elab.Node.NodeTy.ptr⟩,
                       ⟨⟨84, 90⟩, 1, Zigolean.Elab.Node.NodeTy.u32⟩], Zigolean.Elab.Node.NodeTy.u32, Zigolean.Elab.Node.NodeStmt.block
                      ⟨96, 132⟩
                      (Zigolean.Elab.Node.NodeStmt.seq
                        ⟨98, 132⟩
                        (Zigolean.Elab.Node.NodeStmt.fieldStore
                          ⟨98, 112⟩
                          (Zigolean.Elab.Node.NodeExpr.local
                            ⟨98, 99⟩
                            0
                            (Zigolean.Elab.Node.NodeTy.ptr))
                          (Zigolean.Surface.NodeField.payload)
                          (Zigolean.Elab.Node.NodeExpr.local
                            ⟨110, 111⟩
                            1
                            (Zigolean.Elab.Node.NodeTy.u32)))
                        (Zigolean.Elab.Node.NodeStmt.seq
                          ⟨113, 132⟩
                          (Zigolean.Elab.Node.NodeStmt.ret
                            ⟨113, 130⟩
                            (Zigolean.Elab.Node.NodeExpr.field
                              ⟨120, 129⟩
                              (Zigolean.Elab.Node.NodeExpr.local
                                ⟨120, 121⟩
                                0
                                (Zigolean.Elab.Node.NodeTy.ptr))
                              (Zigolean.Surface.NodeField.payload)))
                          (Zigolean.Elab.Node.NodeStmt.skip ⟨96, 132⟩)))⟩, ⟨0, 132⟩⟩

def expectedElab_nodeNext : Zigolean.Elab.Node.NodeModule := ⟨⟨"Node", ⟨6, 10⟩, #[⟨"payload", ⟨29, 36⟩, Zigolean.Surface.Ty.u32 ⟨38, 41⟩, ⟨29, 41⟩⟩,
                          ⟨"next", ⟨43, 47⟩, Zigolean.Surface.Ty.nodeOptPtr ⟨49, 55⟩, ⟨43, 55⟩⟩], ⟨0, 58⟩⟩, ⟨⟨60, 105⟩, "nextOf", [⟨⟨70, 78⟩, 0, Zigolean.Elab.Node.NodeTy.ptr⟩], Zigolean.Elab.Node.NodeTy.optPtr, Zigolean.Elab.Node.NodeStmt.block
                      ⟨87, 105⟩
                      (Zigolean.Elab.Node.NodeStmt.seq
                        ⟨89, 105⟩
                        (Zigolean.Elab.Node.NodeStmt.ret
                          ⟨89, 103⟩
                          (Zigolean.Elab.Node.NodeExpr.field
                            ⟨96, 102⟩
                            (Zigolean.Elab.Node.NodeExpr.local
                              ⟨96, 97⟩
                              0
                              (Zigolean.Elab.Node.NodeTy.ptr))
                            (Zigolean.Surface.NodeField.next)))
                        (Zigolean.Elab.Node.NodeStmt.skip ⟨87, 105⟩))⟩, ⟨0, 105⟩⟩

def expectedElab_nodeUnwrap : Zigolean.Elab.Node.NodeModule := ⟨⟨"Node", ⟨6, 10⟩, #[⟨"payload", ⟨29, 36⟩, Zigolean.Surface.Ty.u32 ⟨38, 41⟩, ⟨29, 41⟩⟩,
                          ⟨"next", ⟨43, 47⟩, Zigolean.Surface.Ty.nodeOptPtr ⟨49, 55⟩, ⟨43, 55⟩⟩], ⟨0, 58⟩⟩, ⟨⟨60, 101⟩, "deref", [⟨⟨69, 78⟩, 0, Zigolean.Elab.Node.NodeTy.optPtr⟩], Zigolean.Elab.Node.NodeTy.ptr, Zigolean.Elab.Node.NodeStmt.block
                      ⟨86, 101⟩
                      (Zigolean.Elab.Node.NodeStmt.seq
                        ⟨88, 101⟩
                        (Zigolean.Elab.Node.NodeStmt.ret
                          ⟨88, 99⟩
                          (Zigolean.Elab.Node.NodeExpr.unwrap
                            ⟨95, 98⟩
                            (Zigolean.Elab.Node.NodeExpr.local
                              ⟨95, 96⟩
                              0
                              (Zigolean.Elab.Node.NodeTy.optPtr))))
                        (Zigolean.Elab.Node.NodeStmt.skip ⟨86, 101⟩))⟩, ⟨0, 101⟩⟩

def expectedElab_nodeSame : Zigolean.Elab.Node.NodeModule := ⟨⟨"Node", ⟨6, 10⟩, #[⟨"payload", ⟨29, 36⟩, Zigolean.Surface.Ty.u32 ⟨38, 41⟩, ⟨29, 41⟩⟩,
                          ⟨"next", ⟨43, 47⟩, Zigolean.Surface.Ty.nodeOptPtr ⟨49, 55⟩, ⟨43, 55⟩⟩], ⟨0, 58⟩⟩, ⟨⟨60, 113⟩, "same", [⟨⟨68, 77⟩, 0, Zigolean.Elab.Node.NodeTy.optPtr⟩,
                       ⟨⟨79, 88⟩, 1, Zigolean.Elab.Node.NodeTy.optPtr⟩], Zigolean.Elab.Node.NodeTy.bool, Zigolean.Elab.Node.NodeStmt.block
                      ⟨95, 113⟩
                      (Zigolean.Elab.Node.NodeStmt.seq
                        ⟨97, 113⟩
                        (Zigolean.Elab.Node.NodeStmt.ret
                          ⟨97, 111⟩
                          (Zigolean.Elab.Node.NodeExpr.cmp
                            ⟨104, 110⟩
                            (Zigolean.Core.CmpOp.eq)
                            (Zigolean.Elab.Node.NodeExpr.local
                              ⟨104, 105⟩
                              0
                              (Zigolean.Elab.Node.NodeTy.optPtr))
                            (Zigolean.Elab.Node.NodeExpr.local
                              ⟨109, 110⟩
                              1
                              (Zigolean.Elab.Node.NodeTy.optPtr))))
                        (Zigolean.Elab.Node.NodeStmt.skip ⟨95, 113⟩))⟩, ⟨0, 113⟩⟩

def expectedElab_nodeDiffers : Zigolean.Elab.Node.NodeModule := ⟨⟨"Node", ⟨6, 10⟩, #[⟨"payload", ⟨29, 36⟩, Zigolean.Surface.Ty.u32 ⟨38, 41⟩, ⟨29, 41⟩⟩,
                          ⟨"next", ⟨43, 47⟩, Zigolean.Surface.Ty.nodeOptPtr ⟨49, 55⟩, ⟨43, 55⟩⟩], ⟨0, 58⟩⟩, ⟨⟨60, 115⟩, "differs", [⟨⟨71, 79⟩, 0, Zigolean.Elab.Node.NodeTy.ptr⟩,
                       ⟨⟨81, 90⟩, 1, Zigolean.Elab.Node.NodeTy.optPtr⟩], Zigolean.Elab.Node.NodeTy.bool, Zigolean.Elab.Node.NodeStmt.block
                      ⟨97, 115⟩
                      (Zigolean.Elab.Node.NodeStmt.seq
                        ⟨99, 115⟩
                        (Zigolean.Elab.Node.NodeStmt.ret
                          ⟨99, 113⟩
                          (Zigolean.Elab.Node.NodeExpr.cmp
                            ⟨106, 112⟩
                            (Zigolean.Core.CmpOp.ne)
                            (Zigolean.Elab.Node.NodeExpr.coerceOpt
                              ⟨106, 107⟩
                              (Zigolean.Elab.Node.NodeExpr.local
                                ⟨106, 107⟩
                                0
                                (Zigolean.Elab.Node.NodeTy.ptr)))
                            (Zigolean.Elab.Node.NodeExpr.local
                              ⟨111, 112⟩
                              1
                              (Zigolean.Elab.Node.NodeTy.optPtr))))
                        (Zigolean.Elab.Node.NodeStmt.skip ⟨97, 115⟩))⟩, ⟨0, 115⟩⟩

def expectedElab_nodeHasNext : Zigolean.Elab.Node.NodeModule := ⟨⟨"Node", ⟨6, 10⟩, #[⟨"payload", ⟨29, 36⟩, Zigolean.Surface.Ty.u32 ⟨38, 41⟩, ⟨29, 41⟩⟩,
                          ⟨"next", ⟨43, 47⟩, Zigolean.Surface.Ty.nodeOptPtr ⟨49, 55⟩, ⟨43, 55⟩⟩], ⟨0, 58⟩⟩, ⟨⟨60, 112⟩, "hasNext", [⟨⟨71, 79⟩, 0, Zigolean.Elab.Node.NodeTy.ptr⟩], Zigolean.Elab.Node.NodeTy.bool, Zigolean.Elab.Node.NodeStmt.block
                      ⟨86, 112⟩
                      (Zigolean.Elab.Node.NodeStmt.seq
                        ⟨88, 112⟩
                        (Zigolean.Elab.Node.NodeStmt.ret
                          ⟨88, 110⟩
                          (Zigolean.Elab.Node.NodeExpr.cmp
                            ⟨95, 109⟩
                            (Zigolean.Core.CmpOp.ne)
                            (Zigolean.Elab.Node.NodeExpr.field
                              ⟨95, 101⟩
                              (Zigolean.Elab.Node.NodeExpr.local
                                ⟨95, 96⟩
                                0
                                (Zigolean.Elab.Node.NodeTy.ptr))
                              (Zigolean.Surface.NodeField.next))
                            (Zigolean.Elab.Node.NodeExpr.nullLit ⟨105, 109⟩)))
                        (Zigolean.Elab.Node.NodeStmt.skip ⟨86, 112⟩))⟩, ⟨0, 112⟩⟩

def expectedElab_nodePayloadZero : Zigolean.Elab.Node.NodeModule := ⟨⟨"Node", ⟨6, 10⟩, #[⟨"payload", ⟨29, 36⟩, Zigolean.Surface.Ty.u32 ⟨38, 41⟩, ⟨29, 41⟩⟩,
                          ⟨"next", ⟨43, 47⟩, Zigolean.Surface.Ty.nodeOptPtr ⟨49, 55⟩, ⟨43, 55⟩⟩], ⟨0, 58⟩⟩, ⟨⟨60, 116⟩, "payloadZero", [⟨⟨75, 83⟩, 0, Zigolean.Elab.Node.NodeTy.ptr⟩], Zigolean.Elab.Node.NodeTy.bool, Zigolean.Elab.Node.NodeStmt.block
                      ⟨90, 116⟩
                      (Zigolean.Elab.Node.NodeStmt.seq
                        ⟨92, 116⟩
                        (Zigolean.Elab.Node.NodeStmt.ret
                          ⟨92, 114⟩
                          (Zigolean.Elab.Node.NodeExpr.cmp
                            ⟨99, 113⟩
                            (Zigolean.Core.CmpOp.eq)
                            (Zigolean.Elab.Node.NodeExpr.field
                              ⟨99, 108⟩
                              (Zigolean.Elab.Node.NodeExpr.local
                                ⟨99, 100⟩
                                0
                                (Zigolean.Elab.Node.NodeTy.ptr))
                              (Zigolean.Surface.NodeField.payload))
                            (Zigolean.Elab.Node.NodeExpr.u32Lit ⟨112, 113⟩ 0)))
                        (Zigolean.Elab.Node.NodeStmt.skip ⟨90, 116⟩))⟩, ⟨0, 116⟩⟩

def expectedElab_nodeBump : Zigolean.Elab.Node.NodeModule := ⟨⟨"Node", ⟨6, 10⟩, #[⟨"payload", ⟨29, 36⟩, Zigolean.Surface.Ty.u32 ⟨38, 41⟩, ⟨29, 41⟩⟩,
                          ⟨"next", ⟨43, 47⟩, Zigolean.Surface.Ty.nodeOptPtr ⟨49, 55⟩, ⟨43, 55⟩⟩], ⟨0, 58⟩⟩, ⟨⟨60, 125⟩, "bump", [⟨⟨68, 76⟩, 0, Zigolean.Elab.Node.NodeTy.ptr⟩], Zigolean.Elab.Node.NodeTy.u32, Zigolean.Elab.Node.NodeStmt.block
                      ⟨82, 125⟩
                      (Zigolean.Elab.Node.NodeStmt.decl
                        ⟨84, 102⟩
                        (Zigolean.Core.Mutability.var)
                        1
                        (Zigolean.Elab.Node.NodeTy.u32)
                        (Zigolean.Elab.Node.NodeExpr.field
                          ⟨92, 101⟩
                          (Zigolean.Elab.Node.NodeExpr.local
                            ⟨92, 93⟩
                            0
                            (Zigolean.Elab.Node.NodeTy.ptr))
                          (Zigolean.Surface.NodeField.payload))
                        (Zigolean.Elab.Node.NodeStmt.seq
                          ⟨103, 125⟩
                          (Zigolean.Elab.Node.NodeStmt.assign
                            ⟨103, 113⟩
                            1
                            (Zigolean.Elab.Node.NodeExpr.add
                              ⟨107, 112⟩
                              (Zigolean.Elab.Node.NodeExpr.local
                                ⟨107, 108⟩
                                1
                                (Zigolean.Elab.Node.NodeTy.u32))
                              (Zigolean.Elab.Node.NodeExpr.u32Lit ⟨111, 112⟩ 1)))
                          (Zigolean.Elab.Node.NodeStmt.seq
                            ⟨114, 125⟩
                            (Zigolean.Elab.Node.NodeStmt.ret
                              ⟨114, 123⟩
                              (Zigolean.Elab.Node.NodeExpr.local
                                ⟨121, 122⟩
                                1
                                (Zigolean.Elab.Node.NodeTy.u32)))
                            (Zigolean.Elab.Node.NodeStmt.skip ⟨82, 125⟩))))⟩, ⟨0, 125⟩⟩
#guard okResult? Fixtures.nodeReverse == some expectedElab_nodeReverse

#guard okResult? Fixtures.nodePeek == some expectedElab_nodePeek

#guard okResult? Fixtures.nodeIsNull == some expectedElab_nodeIsNull

#guard okResult? Fixtures.nodeSetPayload == some expectedElab_nodeSetPayload

#guard okResult? Fixtures.nodeNext == some expectedElab_nodeNext

#guard okResult? Fixtures.nodeUnwrap == some expectedElab_nodeUnwrap

#guard okResult? Fixtures.nodeSame == some expectedElab_nodeSame

#guard okResult? Fixtures.nodeDiffers == some expectedElab_nodeDiffers

#guard okResult? Fixtures.nodeHasNext == some expectedElab_nodeHasNext

#guard okResult? Fixtures.nodePayloadZero == some expectedElab_nodePayloadZero

#guard okResult? Fixtures.nodeBump == some expectedElab_nodeBump

/-! ## Rejected forms: exact kind and span -/

/-- A field read through an optional pointer. -/
def optionalReceiverSource : String :=
  recordUnit "fn f(p: ?*Node) u32 { return p.payload; }"

def expectedOptionalReceiver? : Option NodeError :=
  expectedAt optionalReceiverSource "p.payload" 1 .fieldOnOptional

#guard errOf? optionalReceiverSource == expectedOptionalReceiver?

/-- A field read through a non-pointer receiver. -/
def nonPointerReceiverSource : String :=
  recordUnit "fn f(x: u32) u32 { return x.payload; }"

def expectedNonPointerReceiver? : Option NodeError :=
  expectedAt nonPointerReceiverSource "x.payload" 1 .fieldOnNonPointer

#guard errOf? nonPointerReceiverSource == expectedNonPointerReceiver?

/-- An unwrap of a non-optional receiver. -/
def unwrapNonOptionalSource : String :=
  recordUnit "fn f(p: *Node) *Node { return p.?; }"

def expectedUnwrapNonOptional? : Option NodeError :=
  expectedAt unwrapNonOptionalSource "p.?" 1 .unwrapNonOptional

#guard errOf? unwrapNonOptionalSource == expectedUnwrapNonOptional?

/-- `null` where `u32` is expected. -/
def nullAtU32Source : String :=
  recordUnit "fn f() u32 { return null; }"

def expectedNullAtU32? : Option NodeError :=
  expectedToken nullAtU32Source "null" .nullNeedsPointer

#guard errOf? nullAtU32Source == expectedNullAtU32?

/-- `null` where `*Node` is expected. -/
def nullAtPointerSource : String :=
  recordUnit "fn f() *Node { return null; }"

def expectedNullAtPointer? : Option NodeError :=
  expectedToken nullAtPointerSource "null" .nullNeedsPointer

#guard errOf? nullAtPointerSource == expectedNullAtPointer?

/-- `null == null` has no pointer type to unify at. -/
def nullEqualitySource : String :=
  recordUnit "fn f() bool { return null == null; }"

def expectedNullEquality? : Option NodeError :=
  expectedAt nullEqualitySource "null ==" 4 .nullNeedsPointer

#guard errOf? nullEqualitySource == expectedNullEquality?

/-- Ordering on a pointer. -/
def pointerOrderingSource : String :=
  recordUnit "fn f(p: *Node, q: *Node) bool { return p < q; }"

def expectedPointerOrdering? : Option NodeError :=
  expectedToken pointerOrderingSource "p < q" (.pointerOrdering "<")

#guard errOf? pointerOrderingSource == expectedPointerOrdering?

/-- Ordering with `null` on the right. -/
def pointerOrderingRightNullSource : String :=
  recordUnit "fn f(p: *Node) bool { return p < null; }"

def expectedPointerOrderingRightNull? : Option NodeError :=
  expectedToken pointerOrderingRightNullSource "p < null" (.pointerOrdering "<")

#guard errOf? pointerOrderingRightNullSource == expectedPointerOrderingRightNull?

/-- Ordering with `null` on the left. -/
def pointerOrderingNullLeftSource : String :=
  recordUnit "fn f(p: *Node) bool { return null < p; }"

def expectedPointerOrderingNullLeft? : Option NodeError :=
  expectedToken pointerOrderingNullLeftSource "null < p" (.pointerOrdering "<")

#guard errOf? pointerOrderingNullLeftSource == expectedPointerOrderingNullLeft?

/-- Arithmetic on a pointer. -/
def pointerArithmeticSource : String :=
  recordUnit "fn f(p: *Node) u32 { return p + 1; }"

def expectedPointerArithmetic? : Option NodeError :=
  expectedToken pointerArithmeticSource "p + 1" (.pointerArithmetic "+")

#guard errOf? pointerArithmeticSource == expectedPointerArithmetic?

/-- A field-store base that is not a pointer. -/
def storeBaseNotPointerSource : String :=
  recordUnit "fn f(x: u32) u32 { x.payload = 1; return 0; }"

def expectedStoreBaseNotPointer? : Option NodeError :=
  expectedAt storeBaseNotPointerSource "x.payload = 1" 1 .fieldStoreBaseNotPointer

#guard errOf? storeBaseNotPointerSource == expectedStoreBaseNotPointer?

/-- A field-store base that is the optional pointer. -/
def storeBaseOptionalSource : String :=
  recordUnit "fn f(q: ?*Node) u32 { q.payload = 1; return 0; }"

def expectedStoreBaseOptional? : Option NodeError :=
  expectedAt storeBaseOptionalSource "q.payload = 1" 1 .fieldStoreBaseOptional

#guard errOf? storeBaseOptionalSource == expectedStoreBaseOptional?

/-- A condition that is not exactly `bool`. -/
def nonBoolConditionSource : String :=
  recordUnit "fn f(x: u32) u32 { if (x) { return 1; } return 0; }"

def expectedNonBoolCondition? : Option NodeError :=
  expectedAfter nonBoolConditionSource "if (x)" 4 1 .nonBoolCondition

#guard errOf? nonBoolConditionSource == expectedNonBoolCondition?

/-- An assignment to a `const` binding. -/
def immutableWriteSource : String :=
  recordUnit "fn f() u32 { const x: u32 = 1; x = 2; return 0; }"

def expectedImmutableWrite? : Option NodeError :=
  expectedAt immutableWriteSource "x = 2" 1 (.immutableWrite "x")

#guard errOf? immutableWriteSource == expectedImmutableWrite?

/-- A repeated binding in one scope. -/
def duplicateBindingSource : String :=
  recordUnit "fn f() u32 { const x: u32 = 1; const x: u32 = 2; return 0; }"

def expectedDuplicateBinding? : Option NodeError :=
  expectedToken duplicateBindingSource "const x: u32 = 2;" (.duplicateBinding "x")

#guard errOf? duplicateBindingSource == expectedDuplicateBinding?

/-- A reserved spelling as a binding name, reached by direct construction. -/
def expectedReservedBinding? : Option NodeError :=
  some { span := ⟨10, 20⟩, kind := .reservedBinding "u32" }

#guard (match Zigolean.Elab.Node.elaborateNode reservedBindingModule with
        | .error e => some e
        | .ok _ => none) == expectedReservedBinding?

/-- A body that does not terminate. -/
def nonTerminatingSource : String :=
  recordUnit "fn f() u32 { while (true) { } }"

def expectedNonTerminating? : Option NodeError :=
  expectedClosing nonTerminatingSource .nonTerminatingBody

#guard errOf? nonTerminatingSource == expectedNonTerminating?

/-- A record name other than `Node`. -/
def wrongRecordNameSource : String :=
  "const Root = extern struct { payload: u32, next: ?*Node };\n\nfn f() u32 { return 0; }"

def expectedWrongRecordName? : Option NodeError :=
  expectedToken wrongRecordNameSource "Root" (.recordName "Root")

#guard errOf? wrongRecordNameSource == expectedWrongRecordName?

/-- A first field other than `payload`. -/
def wrongFirstFieldSource : String :=
  "const Node = extern struct { next: ?*Node, payload: u32 };\n\nfn f() u32 { return 0; }"

def expectedWrongFirstField? : Option NodeError :=
  expectedAt wrongFirstFieldSource "next:" 4 (.recordFieldName "next")

#guard errOf? wrongFirstFieldSource == expectedWrongFirstField?

/-- A payload of a type other than `u32`. -/
def wrongPayloadTypeSource : String :=
  "const Node = extern struct { payload: bool, next: ?*Node };\n\nfn f() u32 { return 0; }"

def expectedWrongPayloadType? : Option NodeError :=
  expectedToken wrongPayloadTypeSource "bool" .recordPayloadType

#guard errOf? wrongPayloadTypeSource == expectedWrongPayloadType?

/-- A successor of a type other than `?*Node`. -/
def wrongNextTypeSource : String :=
  "const Node = extern struct { payload: u32, next: *Node };\n\nfn f() u32 { return 0; }"

def expectedWrongNextType? : Option NodeError :=
  expectedAfter wrongNextTypeSource "next: *Node" 6 5 .recordNextType

#guard errOf? wrongNextTypeSource == expectedWrongNextType?

/-- A byte store in a record unit. -/
def byteStoreSource : String :=
  recordUnit "fn f(p: *Node) u32 { p[0] = 1; return 0; }"

def expectedByteStore? : Option NodeError :=
  expectedToken byteStoreSource "p[0]" (.unsupportedStore "byte store")

#guard errOf? byteStoreSource == expectedByteStore?

/-- `.len` in a record unit. -/
def lenSource : String :=
  recordUnit "fn f() u32 { const x: u32 = 1; return x.len; }"

def expectedLen? : Option NodeError :=
  expectedToken lenSource "x.len" (.unsupportedExpression ".len")

#guard errOf? lenSource == expectedLen?

/-- Indexing in a record unit. -/
def indexSource : String :=
  recordUnit "fn f(p: *Node) u32 { return p[0]; }"

def expectedIndex? : Option NodeError :=
  expectedToken indexSource "p[0]" (.unsupportedExpression "index")

#guard errOf? indexSource == expectedIndex?

/-- Subslicing in a record unit. -/
def subsliceSource : String :=
  recordUnit "fn f(p: *Node) u32 { return p[0..1]; }"

def expectedSubslice? : Option NodeError :=
  expectedToken subsliceSource "p[0..1]" (.unsupportedExpression "subslice")

#guard errOf? subsliceSource == expectedSubslice?

/-- `@as` in a record unit. -/
def ascribeSource : String :=
  recordUnit "fn f(p: *Node) *Node { return @as(*Node, p); }"

def expectedAscribe? : Option NodeError :=
  expectedToken ascribeSource "@as(*Node, p)" (.unsupportedExpression "@as")

#guard errOf? ascribeSource == expectedAscribe?

/-- `@intCast` in a record unit. -/
def intCastSource : String :=
  recordUnit "fn f() u32 { return @intCast(1); }"

def expectedIntCast? : Option NodeError :=
  expectedToken intCastSource "@intCast(1)" (.unsupportedExpression "@intCast")

#guard errOf? intCastSource == expectedIntCast?

/-- A `u32` literal outside the destination's range. -/
def outOfRangeSource : String :=
  recordUnit "fn f() u32 { return 4294967296; }"

def expectedOutOfRange? : Option NodeError :=
  expectedToken outOfRangeSource "4294967296" (.literalOutOfRange 4294967296)

#guard errOf? outOfRangeSource == expectedOutOfRange?

/-- A literal with no expected type. -/
def literalNeedsTypeSource : String :=
  recordUnit "fn f() u32 { const x = 1; return 0; }"

def expectedLiteralNeedsType? : Option NodeError :=
  expectedAfter literalNeedsTypeSource "= 1" 2 1 .literalNeedsType

#guard errOf? literalNeedsTypeSource == expectedLiteralNeedsType?

/-- `?*Node` does not coerce to `*Node`. -/
def optionalToPointerSource : String :=
  recordUnit "fn f(p: ?*Node) *Node { return p; }"

def expectedOptionalToPointer? : Option NodeError :=
  expectedAfter optionalToPointerSource "return p" 7 1 (.typeMismatch .ptr .optPtr)

#guard errOf? optionalToPointerSource == expectedOptionalToPointer?

/-- The scalar elaborator rejects a record unit truthfully as having no
scalar function, at the module span. -/
def scalarResult (src : String) : Except Zigolean.Elab.ElabError Zigolean.Core.Func :=
  match Surface.parse src with
  | .ok m => Zigolean.Elab.elaborate m
  | .error _ => .error { span := ⟨0, 0⟩, kind := .noFunction }

def scalarErr? (src : String) : Option Zigolean.Elab.ElabError :=
  match scalarResult src with
  | .error e => some e
  | .ok _ => none

#guard scalarErr? Fixtures.nodePeek ==
  some ⟨⟨0, (parsedModule Fixtures.nodePeek).span.stop⟩,
    Zigolean.Elab.ElabErrorKind.noFunction⟩

end Zigolean.Elab.NodeTests
