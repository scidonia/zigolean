/-
Build-time scenarios for the record unit's surface syntax.

Each scenario drives the public entry point `parse : String → Except
ParseError Module` and asserts the whole result: the exact surface AST of
every admitted fixture, or the exact `ParseError` kind and span of every
rejected form. The fixture strings are the ones in `Fixtures`, and the
rejection spans are derived from the source's own bytes with `findToken?`.
-/

import Zigolean.Surface.Parser
import Zigolean.Surface.Fixtures
import Zigolean.Surface.NodeContract

namespace Zigolean.Surface
namespace NodeTests

/-! ## Fixture identity -/

#guard Fixtures.recordHeader == NodeContract.recordHeader

#guard Fixtures.nodeReverse == NodeContract.nodeReverse

#guard Fixtures.nodePeek == NodeContract.nodePeek

#guard Fixtures.nodeIsNull == NodeContract.nodeIsNull

#guard Fixtures.nodeSetPayload == NodeContract.nodeSetPayload

#guard Fixtures.nodeNext == NodeContract.nodeNext

#guard Fixtures.nodeUnwrap == NodeContract.nodeUnwrap

#guard Fixtures.nodeSame == NodeContract.nodeSame

#guard Fixtures.nodeDiffers == NodeContract.nodeDiffers

#guard Fixtures.nodeHasNext == NodeContract.nodeHasNext

#guard Fixtures.nodePayloadZero == NodeContract.nodePayloadZero

#guard Fixtures.nodeBump == NodeContract.nodeBump

/-! ## Observation helpers -/

/-- The parsed module of a source, or `none` when it is rejected. -/
def moduleOf? (src : String) : Option Module :=
  match parse src with
  | .ok m => some m
  | .error _ => none

/-- The rejection of a source, or `none` when it parses. -/
def errOf? (src : String) : Option ParseError :=
  match parse src with
  | .ok _ => none
  | .error e => some e

/-- The expected rejection whose span starts at the first occurrence of
`needle` and covers `len` bytes from there. -/
def expectedAt (src needle : String) (len : Nat) (kind : ParseErrorKind) :
    Option ParseError :=
  (findToken? src needle).map fun o => { span := Span.of o (o + len), kind := kind }

/-- The expected rejection whose span starts `off` bytes past the first
occurrence of `needle` and covers `len` bytes. -/
def expectedAfter (src needle : String) (off len : Nat) (kind : ParseErrorKind) :
    Option ParseError :=
  (findToken? src needle).map fun o =>
    { span := Span.of (o + off) (o + off + len), kind := kind }

/-- The expected rejection at the end of the input. -/
def expectedEnd (src : String) (kind : ParseErrorKind) : Option ParseError :=
  some { span := Span.of (byteLength src) (byteLength src), kind := kind }

/-- A complete record unit with the given function text. -/
def recordUnit (body : String) : String := Fixtures.recordHeader ++ "\n\n" ++ body

/-! ## Admitted fixtures parse to the exact surface AST -/

def expected_nodeReverse : Zigolean.Surface.Module := ⟨#[], ⟨0, 320⟩, some ⟨⟨"Node", ⟨6, 10⟩, #[⟨"payload", ⟨29, 36⟩, Zigolean.Surface.Ty.u32 ⟨38, 41⟩, ⟨29, 41⟩⟩,
                                        ⟨"next", ⟨43, 47⟩, Zigolean.Surface.Ty.nodeOptPtr ⟨49, 55⟩, ⟨43, 55⟩⟩], ⟨0, 58⟩⟩, ⟨"reverse", #[⟨"head", Zigolean.Surface.Ty.nodeOptPtr ⟨77, 83⟩, ⟨71, 83⟩⟩], Zigolean.Surface.Ty.nodeOptPtr ⟨85, 91⟩, Zigolean.Surface.Block.mk
                                    #[Zigolean.Surface.Stmt.letVar
                                        ⟨98, 122⟩
                                        "prev"
                                        (some (Zigolean.Surface.Ty.nodeOptPtr ⟨108, 114⟩))
                                        (Zigolean.Surface.Expr.nullLit ⟨117, 121⟩),
                                      Zigolean.Surface.Stmt.letVar
                                        ⟨127, 151⟩
                                        "curr"
                                        (some (Zigolean.Surface.Ty.nodeOptPtr ⟨137, 143⟩))
                                        (Zigolean.Surface.Expr.var ⟨146, 150⟩ "head"),
                                      Zigolean.Surface.Stmt.whileLoop
                                        ⟨156, 301⟩
                                        (Zigolean.Surface.Expr.bin
                                          ⟨163, 175⟩
                                          (Zigolean.Surface.BinOp.ne)
                                          (Zigolean.Surface.Expr.var ⟨163, 167⟩ "curr")
                                          (Zigolean.Surface.Expr.nullLit ⟨171, 175⟩))
                                        (Zigolean.Surface.Block.mk
                                          #[Zigolean.Surface.Stmt.letConst
                                              ⟨187, 204⟩
                                              "n"
                                              none
                                              (Zigolean.Surface.Expr.unwrap
                                                ⟨197, 203⟩
                                                (Zigolean.Surface.Expr.var ⟨197, 201⟩ "curr")),
                                            Zigolean.Surface.Stmt.letConst
                                              ⟨213, 233⟩
                                              "next"
                                              none
                                              (Zigolean.Surface.Expr.field
                                                ⟨226, 232⟩
                                                (Zigolean.Surface.Expr.var ⟨226, 227⟩ "n")
                                                (Zigolean.Surface.NodeField.next)),
                                            Zigolean.Surface.Stmt.assign
                                              ⟨242, 256⟩
                                              (Zigolean.Surface.LValue.fieldStore
                                                ⟨242, 248⟩
                                                (Zigolean.Surface.Expr.var ⟨242, 243⟩ "n")
                                                (Zigolean.Surface.NodeField.next))
                                              (Zigolean.Surface.Expr.var ⟨251, 255⟩ "prev"),
                                            Zigolean.Surface.Stmt.assign
                                              ⟨265, 274⟩
                                              (Zigolean.Surface.LValue.local ⟨265, 269⟩ "prev")
                                              (Zigolean.Surface.Expr.var ⟨272, 273⟩ "n"),
                                            Zigolean.Surface.Stmt.assign
                                              ⟨283, 295⟩
                                              (Zigolean.Surface.LValue.local ⟨283, 287⟩ "curr")
                                              (Zigolean.Surface.Expr.var ⟨290, 294⟩ "next")]
                                          ⟨177, 301⟩),
                                      Zigolean.Surface.Stmt.ret
                                        ⟨306, 318⟩
                                        (Zigolean.Surface.Expr.var ⟨313, 317⟩ "prev")]
                                    ⟨92, 320⟩, ⟨60, 320⟩⟩⟩⟩

def expected_nodePeek : Zigolean.Surface.Module := ⟨#[], ⟨0, 103⟩, some ⟨⟨"Node", ⟨6, 10⟩, #[⟨"payload", ⟨29, 36⟩, Zigolean.Surface.Ty.u32 ⟨38, 41⟩, ⟨29, 41⟩⟩,
                                        ⟨"next", ⟨43, 47⟩, Zigolean.Surface.Ty.nodeOptPtr ⟨49, 55⟩, ⟨43, 55⟩⟩], ⟨0, 58⟩⟩, ⟨"peek", #[⟨"p", Zigolean.Surface.Ty.nodePtr ⟨71, 76⟩, ⟨68, 76⟩⟩], Zigolean.Surface.Ty.u32 ⟨78, 81⟩, Zigolean.Surface.Block.mk
                                    #[Zigolean.Surface.Stmt.ret
                                        ⟨84, 101⟩
                                        (Zigolean.Surface.Expr.field
                                          ⟨91, 100⟩
                                          (Zigolean.Surface.Expr.var ⟨91, 92⟩ "p")
                                          (Zigolean.Surface.NodeField.payload))]
                                    ⟨82, 103⟩, ⟨60, 103⟩⟩⟩⟩

def expected_nodeIsNull : Zigolean.Surface.Module := ⟨#[], ⟨0, 107⟩, some ⟨⟨"Node", ⟨6, 10⟩, #[⟨"payload", ⟨29, 36⟩, Zigolean.Surface.Ty.u32 ⟨38, 41⟩, ⟨29, 41⟩⟩,
                                        ⟨"next", ⟨43, 47⟩, Zigolean.Surface.Ty.nodeOptPtr ⟨49, 55⟩, ⟨43, 55⟩⟩], ⟨0, 58⟩⟩, ⟨"isNull", #[⟨"p", Zigolean.Surface.Ty.nodeOptPtr ⟨73, 79⟩, ⟨70, 79⟩⟩], Zigolean.Surface.Ty.bool ⟨81, 85⟩, Zigolean.Surface.Block.mk
                                    #[Zigolean.Surface.Stmt.ret
                                        ⟨88, 105⟩
                                        (Zigolean.Surface.Expr.bin
                                          ⟨95, 104⟩
                                          (Zigolean.Surface.BinOp.eq)
                                          (Zigolean.Surface.Expr.var ⟨95, 96⟩ "p")
                                          (Zigolean.Surface.Expr.nullLit ⟨100, 104⟩))]
                                    ⟨86, 107⟩, ⟨60, 107⟩⟩⟩⟩

def expected_nodeSetPayload : Zigolean.Surface.Module := ⟨#[], ⟨0, 132⟩, some ⟨⟨"Node", ⟨6, 10⟩, #[⟨"payload", ⟨29, 36⟩, Zigolean.Surface.Ty.u32 ⟨38, 41⟩, ⟨29, 41⟩⟩,
                                        ⟨"next", ⟨43, 47⟩, Zigolean.Surface.Ty.nodeOptPtr ⟨49, 55⟩, ⟨43, 55⟩⟩], ⟨0, 58⟩⟩, ⟨"setPayload", #[⟨"p", Zigolean.Surface.Ty.nodePtr ⟨77, 82⟩, ⟨74, 82⟩⟩,
                                      ⟨"v", Zigolean.Surface.Ty.u32 ⟨87, 90⟩, ⟨84, 90⟩⟩], Zigolean.Surface.Ty.u32 ⟨92, 95⟩, Zigolean.Surface.Block.mk
                                    #[Zigolean.Surface.Stmt.assign
                                        ⟨98, 112⟩
                                        (Zigolean.Surface.LValue.fieldStore
                                          ⟨98, 107⟩
                                          (Zigolean.Surface.Expr.var ⟨98, 99⟩ "p")
                                          (Zigolean.Surface.NodeField.payload))
                                        (Zigolean.Surface.Expr.var ⟨110, 111⟩ "v"),
                                      Zigolean.Surface.Stmt.ret
                                        ⟨113, 130⟩
                                        (Zigolean.Surface.Expr.field
                                          ⟨120, 129⟩
                                          (Zigolean.Surface.Expr.var ⟨120, 121⟩ "p")
                                          (Zigolean.Surface.NodeField.payload))]
                                    ⟨96, 132⟩, ⟨60, 132⟩⟩⟩⟩

def expected_nodeNext : Zigolean.Surface.Module := ⟨#[], ⟨0, 105⟩, some ⟨⟨"Node", ⟨6, 10⟩, #[⟨"payload", ⟨29, 36⟩, Zigolean.Surface.Ty.u32 ⟨38, 41⟩, ⟨29, 41⟩⟩,
                                        ⟨"next", ⟨43, 47⟩, Zigolean.Surface.Ty.nodeOptPtr ⟨49, 55⟩, ⟨43, 55⟩⟩], ⟨0, 58⟩⟩, ⟨"nextOf", #[⟨"n", Zigolean.Surface.Ty.nodePtr ⟨73, 78⟩, ⟨70, 78⟩⟩], Zigolean.Surface.Ty.nodeOptPtr ⟨80, 86⟩, Zigolean.Surface.Block.mk
                                    #[Zigolean.Surface.Stmt.ret
                                        ⟨89, 103⟩
                                        (Zigolean.Surface.Expr.field
                                          ⟨96, 102⟩
                                          (Zigolean.Surface.Expr.var ⟨96, 97⟩ "n")
                                          (Zigolean.Surface.NodeField.next))]
                                    ⟨87, 105⟩, ⟨60, 105⟩⟩⟩⟩

def expected_nodeUnwrap : Zigolean.Surface.Module := ⟨#[], ⟨0, 101⟩, some ⟨⟨"Node", ⟨6, 10⟩, #[⟨"payload", ⟨29, 36⟩, Zigolean.Surface.Ty.u32 ⟨38, 41⟩, ⟨29, 41⟩⟩,
                                        ⟨"next", ⟨43, 47⟩, Zigolean.Surface.Ty.nodeOptPtr ⟨49, 55⟩, ⟨43, 55⟩⟩], ⟨0, 58⟩⟩, ⟨"deref", #[⟨"p", Zigolean.Surface.Ty.nodeOptPtr ⟨72, 78⟩, ⟨69, 78⟩⟩], Zigolean.Surface.Ty.nodePtr ⟨80, 85⟩, Zigolean.Surface.Block.mk
                                    #[Zigolean.Surface.Stmt.ret
                                        ⟨88, 99⟩
                                        (Zigolean.Surface.Expr.unwrap
                                          ⟨95, 98⟩
                                          (Zigolean.Surface.Expr.var ⟨95, 96⟩ "p"))]
                                    ⟨86, 101⟩, ⟨60, 101⟩⟩⟩⟩

def expected_nodeSame : Zigolean.Surface.Module := ⟨#[], ⟨0, 113⟩, some ⟨⟨"Node", ⟨6, 10⟩, #[⟨"payload", ⟨29, 36⟩, Zigolean.Surface.Ty.u32 ⟨38, 41⟩, ⟨29, 41⟩⟩,
                                        ⟨"next", ⟨43, 47⟩, Zigolean.Surface.Ty.nodeOptPtr ⟨49, 55⟩, ⟨43, 55⟩⟩], ⟨0, 58⟩⟩, ⟨"same", #[⟨"p", Zigolean.Surface.Ty.nodeOptPtr ⟨71, 77⟩, ⟨68, 77⟩⟩,
                                      ⟨"q", Zigolean.Surface.Ty.nodeOptPtr ⟨82, 88⟩, ⟨79, 88⟩⟩], Zigolean.Surface.Ty.bool ⟨90, 94⟩, Zigolean.Surface.Block.mk
                                    #[Zigolean.Surface.Stmt.ret
                                        ⟨97, 111⟩
                                        (Zigolean.Surface.Expr.bin
                                          ⟨104, 110⟩
                                          (Zigolean.Surface.BinOp.eq)
                                          (Zigolean.Surface.Expr.var ⟨104, 105⟩ "p")
                                          (Zigolean.Surface.Expr.var ⟨109, 110⟩ "q"))]
                                    ⟨95, 113⟩, ⟨60, 113⟩⟩⟩⟩

def expected_nodeDiffers : Zigolean.Surface.Module := ⟨#[], ⟨0, 115⟩, some ⟨⟨"Node", ⟨6, 10⟩, #[⟨"payload", ⟨29, 36⟩, Zigolean.Surface.Ty.u32 ⟨38, 41⟩, ⟨29, 41⟩⟩,
                                        ⟨"next", ⟨43, 47⟩, Zigolean.Surface.Ty.nodeOptPtr ⟨49, 55⟩, ⟨43, 55⟩⟩], ⟨0, 58⟩⟩, ⟨"differs", #[⟨"p", Zigolean.Surface.Ty.nodePtr ⟨74, 79⟩, ⟨71, 79⟩⟩,
                                      ⟨"q", Zigolean.Surface.Ty.nodeOptPtr ⟨84, 90⟩, ⟨81, 90⟩⟩], Zigolean.Surface.Ty.bool ⟨92, 96⟩, Zigolean.Surface.Block.mk
                                    #[Zigolean.Surface.Stmt.ret
                                        ⟨99, 113⟩
                                        (Zigolean.Surface.Expr.bin
                                          ⟨106, 112⟩
                                          (Zigolean.Surface.BinOp.ne)
                                          (Zigolean.Surface.Expr.var ⟨106, 107⟩ "p")
                                          (Zigolean.Surface.Expr.var ⟨111, 112⟩ "q"))]
                                    ⟨97, 115⟩, ⟨60, 115⟩⟩⟩⟩

def expected_nodeHasNext : Zigolean.Surface.Module := ⟨#[], ⟨0, 112⟩, some ⟨⟨"Node", ⟨6, 10⟩, #[⟨"payload", ⟨29, 36⟩, Zigolean.Surface.Ty.u32 ⟨38, 41⟩, ⟨29, 41⟩⟩,
                                        ⟨"next", ⟨43, 47⟩, Zigolean.Surface.Ty.nodeOptPtr ⟨49, 55⟩, ⟨43, 55⟩⟩], ⟨0, 58⟩⟩, ⟨"hasNext", #[⟨"n", Zigolean.Surface.Ty.nodePtr ⟨74, 79⟩, ⟨71, 79⟩⟩], Zigolean.Surface.Ty.bool ⟨81, 85⟩, Zigolean.Surface.Block.mk
                                    #[Zigolean.Surface.Stmt.ret
                                        ⟨88, 110⟩
                                        (Zigolean.Surface.Expr.bin
                                          ⟨95, 109⟩
                                          (Zigolean.Surface.BinOp.ne)
                                          (Zigolean.Surface.Expr.field
                                            ⟨95, 101⟩
                                            (Zigolean.Surface.Expr.var ⟨95, 96⟩ "n")
                                            (Zigolean.Surface.NodeField.next))
                                          (Zigolean.Surface.Expr.nullLit ⟨105, 109⟩))]
                                    ⟨86, 112⟩, ⟨60, 112⟩⟩⟩⟩

def expected_nodePayloadZero : Zigolean.Surface.Module := ⟨#[], ⟨0, 116⟩, some ⟨⟨"Node", ⟨6, 10⟩, #[⟨"payload", ⟨29, 36⟩, Zigolean.Surface.Ty.u32 ⟨38, 41⟩, ⟨29, 41⟩⟩,
                                        ⟨"next", ⟨43, 47⟩, Zigolean.Surface.Ty.nodeOptPtr ⟨49, 55⟩, ⟨43, 55⟩⟩], ⟨0, 58⟩⟩, ⟨"payloadZero", #[⟨"p", Zigolean.Surface.Ty.nodePtr ⟨78, 83⟩, ⟨75, 83⟩⟩], Zigolean.Surface.Ty.bool ⟨85, 89⟩, Zigolean.Surface.Block.mk
                                    #[Zigolean.Surface.Stmt.ret
                                        ⟨92, 114⟩
                                        (Zigolean.Surface.Expr.bin
                                          ⟨99, 113⟩
                                          (Zigolean.Surface.BinOp.eq)
                                          (Zigolean.Surface.Expr.field
                                            ⟨99, 108⟩
                                            (Zigolean.Surface.Expr.var ⟨99, 100⟩ "p")
                                            (Zigolean.Surface.NodeField.payload))
                                          (Zigolean.Surface.Expr.intLit ⟨112, 113⟩ 0))]
                                    ⟨90, 116⟩, ⟨60, 116⟩⟩⟩⟩

def expected_nodeBump : Zigolean.Surface.Module := ⟨#[], ⟨0, 125⟩, some ⟨⟨"Node", ⟨6, 10⟩, #[⟨"payload", ⟨29, 36⟩, Zigolean.Surface.Ty.u32 ⟨38, 41⟩, ⟨29, 41⟩⟩,
                                        ⟨"next", ⟨43, 47⟩, Zigolean.Surface.Ty.nodeOptPtr ⟨49, 55⟩, ⟨43, 55⟩⟩], ⟨0, 58⟩⟩, ⟨"bump", #[⟨"p", Zigolean.Surface.Ty.nodePtr ⟨71, 76⟩, ⟨68, 76⟩⟩], Zigolean.Surface.Ty.u32 ⟨78, 81⟩, Zigolean.Surface.Block.mk
                                    #[Zigolean.Surface.Stmt.letVar
                                        ⟨84, 102⟩
                                        "v"
                                        none
                                        (Zigolean.Surface.Expr.field
                                          ⟨92, 101⟩
                                          (Zigolean.Surface.Expr.var ⟨92, 93⟩ "p")
                                          (Zigolean.Surface.NodeField.payload)),
                                      Zigolean.Surface.Stmt.assign
                                        ⟨103, 113⟩
                                        (Zigolean.Surface.LValue.local ⟨103, 104⟩ "v")
                                        (Zigolean.Surface.Expr.bin
                                          ⟨107, 112⟩
                                          (Zigolean.Surface.BinOp.add)
                                          (Zigolean.Surface.Expr.var ⟨107, 108⟩ "v")
                                          (Zigolean.Surface.Expr.intLit ⟨111, 112⟩ 1)),
                                      Zigolean.Surface.Stmt.ret
                                        ⟨114, 123⟩
                                        (Zigolean.Surface.Expr.var ⟨121, 122⟩ "v")]
                                    ⟨82, 125⟩, ⟨60, 125⟩⟩⟩⟩
#guard moduleOf? Fixtures.nodeReverse == some expected_nodeReverse

#guard moduleOf? Fixtures.nodePeek == some expected_nodePeek

#guard moduleOf? Fixtures.nodeIsNull == some expected_nodeIsNull

#guard moduleOf? Fixtures.nodeSetPayload == some expected_nodeSetPayload

#guard moduleOf? Fixtures.nodeNext == some expected_nodeNext

#guard moduleOf? Fixtures.nodeUnwrap == some expected_nodeUnwrap

#guard moduleOf? Fixtures.nodeSame == some expected_nodeSame

#guard moduleOf? Fixtures.nodeDiffers == some expected_nodeDiffers

#guard moduleOf? Fixtures.nodeHasNext == some expected_nodeHasNext

#guard moduleOf? Fixtures.nodePayloadZero == some expected_nodePayloadZero

#guard moduleOf? Fixtures.nodeBump == some expected_nodeBump

/-! ## Rejected forms: exact kind and span -/

/-- A record declaration without `extern` is not a record unit. -/
def nonExternSource : String :=
  "const Node = struct { payload: u32, next: ?*Node };\n\nfn f() u32 { return 0; }"

def expectedNonExtern? : Option ParseError :=
  expectedAt nonExternSource "const" 5 (.unsupportedForm "top-level declaration")

#guard errOf? nonExternSource == expectedNonExtern?

/-- A third record field is outside the two-field record. -/
def threeFieldsSource : String :=
  "const Node = extern struct { payload: u32, next: ?*Node, extra: u8 };\n\nfn f() u32 { return 0; }"

def expectedThreeFields? : Option ParseError :=
  expectedAt threeFieldsSource "extra" 5 (.unsupportedForm "record field")

#guard errOf? threeFieldsSource == expectedThreeFields?

/-- A trailing comma after the second field is rejected where `}` was required. -/
def trailingCommaSource : String :=
  "const Node = extern struct { payload: u32, next: ?*Node, };\n\nfn f() u32 { return 0; }"

def expectedTrailingComma? : Option ParseError :=
  expectedAt trailingCommaSource ", }" 1 (.unexpectedToken "}" ",")

#guard errOf? trailingCommaSource == expectedTrailingComma?

/-- A record without its function ends where `fn` was required. -/
def recordWithoutFunctionSource : String := Fixtures.recordHeader

def expectedRecordWithoutFunction? : Option ParseError :=
  expectedEnd recordWithoutFunctionSource (.unexpectedEnd "fn")

#guard errOf? recordWithoutFunctionSource == expectedRecordWithoutFunction?

/-- A second function after the record unit's one function is rejected. -/
def secondFunctionSource : String :=
  recordUnit "fn f() u32 { return 0; } fn g() u32 { return 1; }"

def expectedSecondFunction? : Option ParseError :=
  expectedAt secondFunctionSource "fn g" 2 (.unsupportedForm "top-level declaration")

#guard errOf? secondFunctionSource == expectedSecondFunction?

/-- A second top-level declaration after the function is rejected at `const`. -/
def secondDeclarationSource : String :=
  recordUnit ("fn f() u32 { return 0; }\n" ++
    "const Root = extern struct { payload: u32, next: ?*Node };")

def expectedSecondDeclaration? : Option ParseError :=
  expectedAt secondDeclarationSource "const Root" 5 (.unsupportedForm "top-level declaration")

#guard errOf? secondDeclarationSource == expectedSecondDeclaration?

/-- An optional type other than `?*Node` is rejected at its `?`. -/
def optionalFieldSource : String :=
  recordUnit "fn f(x: ?u32) u32 { return 0; }"

def expectedOptionalField? : Option ParseError :=
  expectedAt optionalFieldSource "?u32" 1 (.unsupportedType "optional type")

#guard errOf? optionalFieldSource == expectedOptionalField?

/-- A doubly optional type is rejected at its first `?`. -/
def doublyOptionalSource : String :=
  "const Node = extern struct { payload: u32, next: ??*Node };\n\nfn f() u32 { return 0; }"

def expectedDoublyOptional? : Option ParseError :=
  expectedAt doublyOptionalSource "??" 1 (.unsupportedType "optional type")

#guard errOf? doublyOptionalSource == expectedDoublyOptional?

/-- A pointer other than `*Node` is rejected over the star and its operand. -/
def pointerFieldSource : String :=
  "const Node = extern struct { payload: u32, next: *u8 };\n\nfn f() u32 { return 0; }"

def expectedPointerField? : Option ParseError :=
  expectedAt pointerFieldSource "*u8" 3 (.unsupportedType "pointer type")

#guard errOf? pointerFieldSource == expectedPointerField?

/-- A pointer to another optional type is rejected over `*?`. -/
def pointerOptionalSource : String :=
  "const Node = extern struct { payload: u32, next: *?*Node };\n\nfn f() u32 { return 0; }"

def expectedPointerOptional? : Option ParseError :=
  expectedAt pointerOptionalSource "*?" 2 (.unsupportedType "pointer type")

#guard errOf? pointerOptionalSource == expectedPointerOptional?

/-- `u8` is outside the record-unit type set. -/
def u8FieldSource : String :=
  "const Node = extern struct { payload: u8, next: ?*Node };\n\nfn f() u32 { return 0; }"

def expectedU8Field? : Option ParseError :=
  expectedAt u8FieldSource "u8" 2 (.unsupportedType "u8")

#guard errOf? u8FieldSource == expectedU8Field?

/-- `u64` is outside the record-unit type set. -/
def u64FieldSource : String :=
  "const Node = extern struct { payload: u64, next: ?*Node };\n\nfn f() u32 { return 0; }"

def expectedU64Field? : Option ParseError :=
  expectedAt u64FieldSource "u64" 3 (.unsupportedType "u64")

#guard errOf? u64FieldSource == expectedU64Field?

/-- `usize` is outside the record-unit type set. -/
def usizeFieldSource : String :=
  "const Node = extern struct { payload: usize, next: ?*Node };\n\nfn f() u32 { return 0; }"

def expectedUsizeField? : Option ParseError :=
  expectedAt usizeFieldSource "usize" 5 (.unsupportedType "usize")

#guard errOf? usizeFieldSource == expectedUsizeField?

/-- A slice type is rejected at its opening bracket. -/
def sliceFieldSource : String :=
  "const Node = extern struct { payload: []u8, next: ?*Node };\n\nfn f() u32 { return 0; }"

def expectedSliceField? : Option ParseError :=
  expectedAt sliceFieldSource "[" 1 (.unsupportedType "slice type")

#guard errOf? sliceFieldSource == expectedSliceField?

/-- An unwrap on the left of an assignment is not an assignment target. -/
def unwrapTargetSource : String :=
  recordUnit "fn f(p: ?*Node) u32 { p.? = 0; return 0; }"

def expectedUnwrapTarget? : Option ParseError :=
  expectedAfter unwrapTargetSource "p.?" 2 1 (.invalidAssignmentTarget "?")

#guard errOf? unwrapTargetSource == expectedUnwrapTarget?

/-- An `orelse` expression is rejected where the statement's `;` was required. -/
def orelseSource : String :=
  recordUnit "fn f() u32 { return 1 orelse 2; }"

def expectedOrelse? : Option ParseError :=
  expectedAt orelseSource "orelse" 6 (.unexpectedToken "';'" "orelse")

#guard errOf? orelseSource == expectedOrelse?

/-- An optional capture is outside the statement grammar; the opening `|` is an
unsupported operator. -/
def optionalCaptureSource : String :=
  recordUnit "fn f(p: ?*Node) u32 { if (p) |n| { return 0; } return 0; }"

def expectedOptionalCapture? : Option ParseError :=
  expectedAt optionalCaptureSource "|" 1 (.unsupportedOperator "|")

#guard errOf? optionalCaptureSource == expectedOptionalCapture?

/-- `undefined` is a reserved spelling and cannot initialize a binding. -/
def undefinedInitSource : String :=
  recordUnit "fn f() u32 { var x: ?*Node = undefined; return 0; }"

def expectedUndefinedInit? : Option ParseError :=
  expectedAt undefinedInitSource "undefined" 9 (.unsupportedKeyword "undefined")

#guard errOf? undefinedInitSource == expectedUndefinedInit?

end NodeTests
end Zigolean.Surface
