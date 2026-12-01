/-
Recursive-descent parser for the admitted Zig surface.

`parse : String → Except ParseError Module` is the entry point. It lexes the
whole input, then walks the token array once with a cursor: deterministic, no
backtracking, first error wins. The parser is untrusted by design — no theorem
depends on it — so its internal recursive functions are `partial`, which keeps
them `#guard`-testable without termination proofs.
-/

import Zigolean.Surface.Span
import Zigolean.Surface.Error
import Zigolean.Surface.Ast
import Zigolean.Surface.Lexer

namespace Zigolean.Surface

open Lexer (TokenKind Tok)

/-- Parser state: the token array, the cursor, and the input's byte length. -/
structure PState where
  toks : Array Tok
  pos : Nat
  srcStop : Nat

/-- A parser action: state-threading over `Except ParseError`. -/
abbrev P (α : Type) := StateT PState (Except ParseError) α

instance : Nonempty (P α) :=
  ⟨fun _ => .error ⟨Span.of 0 0, .unexpectedEnd ""⟩⟩

namespace Parser

/-- Abort with a rejection reason at the given span. -/
def failWith (span : Span) (kind : ParseErrorKind) : P α := fun _ => throw ⟨span, kind⟩

/-- The current token, rejecting a string or character literal at the position
where the parser reaches it. -/
def peek? : P (Option Tok) := do
  let s ← get
  match s.toks[s.pos]? with
  | some t =>
    match t.kind with
    | .stringLit _ => failWith t.span (.unsupportedLiteral "string")
    | .charLit _ => failWith t.span (.unsupportedLiteral "char")
    | _ => pure (some t)
  | none => pure none

def advance : P Unit := modify fun s => { s with pos := s.pos + 1 }

def endSpan : P Span := do
  let s ← get
  pure (Span.of s.srcStop s.srcStop)

def failEnd (expected : String) : P α := do
  failWith (← endSpan) (.unexpectedEnd expected)

/-- Consume a token of exactly this kind, returning its span. -/
def expectTok (k : TokenKind) (expected : String) : P Span := do
  match ← peek? with
  | some t =>
    if t.kind == k then do
      advance
      pure t.span
    else
      failWith t.span (.unexpectedToken expected t.kind.text)
  | none => failEnd expected

/-- Words reserved by the surface but not admitted; they are lexed as
identifiers and rejected by name wherever an identifier may appear: a
declaration, statement, type, or expression start, or a name position such as
a function name, parameter, or binding. -/
def reservedWords : List String :=
  ["for", "switch", "break", "continue", "defer", "comptime", "unreachable",
   "pub", "export", "extern", "test", "usingnamespace", "and", "or", "orelse",
   "catch", "try", "async", "await", "suspend", "nosuspend", "asm", "align",
   "allowzero", "callconv", "threadlocal", "linksection", "noinline", "inline",
   "packed", "enum", "struct", "union", "opaque", "error", "anyerror", "void",
   "null", "undefined", "_"]

def isReserved (n : String) : Bool := reservedWords.contains n

/-- Consume an identifier token, returning its name and span. A reserved word
is rejected at its own span rather than consumed as a name. -/
def expectIdent : P (String × Span) := do
  match ← peek? with
  | some t =>
    match t.kind with
    | .ident n =>
      if isReserved n then failWith t.span (.unsupportedKeyword n)
      else do
        advance
        pure (n, t.span)
    | k => failWith t.span (.unexpectedToken "identifier" k.text)
  | none => failEnd "identifier"

/-- Consume `=` or report the token found as an invalid assignment target. -/
def expectAssignEq : P Unit := do
  match ← peek? with
  | some t =>
    if t.kind == .eq then advance
    else failWith t.span (.invalidAssignmentTarget t.kind.text)
  | none => failEnd "'='"

/-- Comparison operators, with their source spelling. -/
def cmpOpOf (k : TokenKind) : Option (BinOp × String) :=
  if k == .eqEq then some (.eq, "==")
  else if k == .neq then some (.ne, "!=")
  else if k == .lt then some (.lt, "<")
  else if k == .le then some (.le, "<=")
  else if k == .gt then some (.gt, ">")
  else if k == .ge then some (.ge, ">=")
  else none

/-- Additive operators, with their source spelling. -/
def addOpOf (k : TokenKind) : Option (BinOp × String) :=
  if k == .plus then some (.add, "+")
  else if k == .plusPercent then some (.addWrap, "+%")
  else if k == .minus then some (.sub, "-")
  else none

/-- Operators accepted at an expression's operator position but outside the
admitted set, with their source spelling. -/
def unsupportedOpOf (k : TokenKind) : Option String :=
  if k == .star then some "*"
  else
    match k with
    | .ident n => if n = "and" then some "and" else if n = "or" then some "or" else none
    | _ => none

/-- Whether an optional `const` follows the `[]` of a slice type. -/
partial def parseSliceConst : P Bool := do
  match ← peek? with
  | some t =>
    match t.kind with
    | .kwConst => do
      advance
      pure true
    | _ => pure false
  | none => pure false

/-- Parse an admitted type. -/
partial def parseTy : P Ty := do
  match ← peek? with
  | none => failEnd "type"
  | some t =>
    match t.kind with
    | .ident n =>
      if n = "bool" then do
        advance
        pure (Ty.bool t.span)
      else if n = "u8" then do
        advance
        pure (Ty.u8 t.span)
      else if n = "u32" then do
        advance
        pure (Ty.u32 t.span)
      else if n = "u64" then do
        advance
        pure (Ty.u64 t.span)
      else if n = "usize" then do
        advance
        pure (Ty.usize t.span)
      else failWith t.span (.unsupportedType n)
    | .lbracket => do
      advance
      match ← peek? with
      | none => failEnd "']'"
      | some t2 =>
        match t2.kind with
        | .rbracket => do
          advance
          let isConst ← parseSliceConst
          let elem ← parseTy
          match elem with
          | .u8 _ => pure (.slice (Span.of t.span.start elem.span.stop) isConst elem)
          | _ => failWith elem.span (.unsupportedType "slice element type")
        | .intLit _ => failWith t2.span (.unexpectedToken "']'" t2.kind.text)
        | _ => failWith (Span.of t.span.start t2.span.stop) (.unsupportedType "array type")
    | .star => do
      advance
      let elem ← parseTy
      failWith (Span.of t.span.start elem.span.stop) (.unsupportedType "pointer type")
    | k => failWith t.span (.unsupportedType k.text)

/-- Parse one parameter, `name: type`. -/
partial def parseParam : P Param := do
  let (name, nsp) ← expectIdent
  let _ ← expectTok .colon "':'"
  let ty ← parseTy
  pure { name := name, ty := ty, span := Span.of nsp.start ty.span.stop }

/-- Accumulated state while scanning lvalue suffixes. -/
structure LvAcc where
  e : Expr
  count : Nat
  lastIndex : Bool

mutual

  partial def parseStmt : P Stmt := do
    match ← peek? with
    | none => failEnd "statement"
    | some t =>
      match t.kind with
      | .kwConst => parseLet true
      | .kwVar => parseLet false
      | .kwIf => parseIf
      | .kwWhile => parseWhile
      | .kwReturn => parseReturn
      | .lbrace => do
        let b ← parseBlock
        pure (.nestedBlock b)
      | .ident n =>
        if isReserved n then failWith t.span (.unsupportedKeyword n)
        else parseAssign
      | k => failWith t.span (.unexpectedToken "statement" k.text)

  partial def parseBlock : P Block := do
    let lb ← expectTok .lbrace "'{'"
    let stmts ← parseStmts #[]
    let rb ← expectTok .rbrace "'}'"
    pure (.mk stmts (Span.of lb.start rb.stop))

  partial def parseStmts (acc : Array Stmt) : P (Array Stmt) := do
    match ← peek? with
    | none => failEnd "'}'"
    | some t =>
      if t.kind == .rbrace then pure acc
      else parseStmts (acc.push (← parseStmt))

  partial def parseLet (isConst : Bool) : P Stmt := do
    let kw ← if isConst then expectTok .kwConst "const" else expectTok .kwVar "var"
    let (name, _) ← expectIdent
    let ty? ← parseOptTy
    let _ ← expectTok .eq "'='"
    let init ← parseExpr
    let semi ← expectTok .semi "';'"
    let span := Span.of kw.start semi.stop
    if isConst then pure (.letConst span name ty? init)
    else pure (.letVar span name ty? init)

  partial def parseOptTy : P (Option Ty) := do
    match ← peek? with
    | some t =>
      match t.kind with
      | .colon => do
        advance
        let ty ← parseTy
        pure (some ty)
      | _ => pure none
    | none => pure none

  partial def parseIf : P Stmt := do
    let ifSpan ← expectTok .kwIf "if"
    let _ ← expectTok .lparen "'('"
    let cond ← parseExpr
    let _ ← expectTok .rparen "')'"
    let thenB ← parseBlock
    match ← peek? with
    | some t =>
      match t.kind with
      | .kwElse => do
        advance
        match ← peek? with
        | none => failEnd "else branch"
        | some t2 =>
          match t2.kind with
          | .kwIf => do
            let nested ← parseIf
            let elseB : Block := .mk #[nested] nested.span
            pure (.ifThen (Span.of ifSpan.start elseB.span.stop) cond thenB (some elseB))
          | _ => do
            let elseB ← parseBlock
            pure (.ifThen (Span.of ifSpan.start elseB.span.stop) cond thenB (some elseB))
      | _ => pure (.ifThen (Span.of ifSpan.start thenB.span.stop) cond thenB none)
    | none => pure (.ifThen (Span.of ifSpan.start thenB.span.stop) cond thenB none)

  partial def parseWhile : P Stmt := do
    let kw ← expectTok .kwWhile "while"
    let _ ← expectTok .lparen "'('"
    let cond ← parseExpr
    let _ ← expectTok .rparen "')'"
    let body ← parseBlock
    pure (.whileLoop (Span.of kw.start body.span.stop) cond body)

  partial def parseReturn : P Stmt := do
    let kw ← expectTok .kwReturn "return"
    let value ← parseExpr
    let semi ← expectTok .semi "';'"
    pure (.ret (Span.of kw.start semi.stop) value)

  partial def parseAssign : P Stmt := do
    let lhs ← parseLValue
    expectAssignEq
    let value ← parseExpr
    let semi ← expectTok .semi "';'"
    pure (.assign (Span.of lhs.span.start semi.stop) lhs value)

  partial def parseLValue : P LValue := do
    let (name, nsp) ← expectIdent
    let acc ← parseLvSuffixes { e := .var nsp name, count := 0, lastIndex := false }
    if acc.count == 0 then
      pure (.local nsp name)
    else if acc.lastIndex then
      match acc.e with
      | .index sp base idx => pure (.byteStore sp base idx)
      | _ => failWith nsp (.invalidAssignmentTarget "assignment target")
    else
      match ← peek? with
      | some t => failWith t.span (.invalidAssignmentTarget t.kind.text)
      | none => failEnd "assignment target"

  partial def parseLvSuffixes (acc : LvAcc) : P LvAcc := do
    match ← peek? with
    | some t =>
      match t.kind with
      | .lbracket => do
        advance
        let lo ← parseExpr
        match ← peek? with
        | none => failEnd "']'"
        | some t2 =>
          match t2.kind with
          | .dotDot => do
            advance
            let hi ← parseExpr
            let rb ← expectTok .rbracket "']'"
            parseLvSuffixes
              { e := .subslice (Span.of acc.e.span.start rb.stop) acc.e lo hi,
                count := acc.count + 1, lastIndex := false }
          | _ => do
            let rb ← expectTok .rbracket "']'"
            parseLvSuffixes
              { e := .index (Span.of acc.e.span.start rb.stop) acc.e lo,
                count := acc.count + 1, lastIndex := true }
      | _ => pure acc
    | none => pure acc

  partial def parseExpr : P Expr := parseCmp

  partial def parseCmp : P Expr := do
    let lhs ← parseAdd
    match ← peek? with
    | some t =>
      match cmpOpOf t.kind with
      | some (op, _) => do
        advance
        let rhs ← parseAdd
        match ← peek? with
        | some t2 =>
          match cmpOpOf t2.kind with
          | some (_, text2) => failWith t2.span (.chainedComparison text2)
          | none => pure (.bin (Span.of lhs.span.start rhs.span.stop) op lhs rhs)
        | none => pure (.bin (Span.of lhs.span.start rhs.span.stop) op lhs rhs)
      | none => pure lhs
    | none => pure lhs

  partial def parseAdd : P Expr := do
    let lhs ← parsePostfix
    parseAddLoop lhs

  partial def parseAddLoop (lhs : Expr) : P Expr := do
    match ← peek? with
    | some t =>
      match addOpOf t.kind with
      | some (op, _) => do
        advance
        let rhs ← parsePostfix
        parseAddLoop (.bin (Span.of lhs.span.start rhs.span.stop) op lhs rhs)
      | none =>
        match unsupportedOpOf t.kind with
        | some op => failWith t.span (.unsupportedOperator op)
        | none => pure lhs
    | none => pure lhs

  partial def parsePostfix : P Expr := do
    let p ← parsePrimary
    parsePostfixLoop p

  partial def parsePostfixLoop (e : Expr) : P Expr := do
    match ← peek? with
    | some t =>
      match t.kind with
      | .dot => do
        advance
        match ← peek? with
        | none => failEnd "field name"
        | some t2 =>
          match t2.kind with
          | .ident n =>
            if n = "len" then do
              advance
              parsePostfixLoop (.len (Span.of e.span.start t2.span.stop) e)
            else
              failWith (Span.of t.span.start t2.span.stop) (.unsupportedField n)
          | k => failWith (Span.of t.span.start t2.span.stop) (.unsupportedField k.text)
      | .lbracket => do
        advance
        let lo ← parseExpr
        match ← peek? with
        | none => failEnd "']'"
        | some t2 =>
          match t2.kind with
          | .dotDot => do
            advance
            let hi ← parseExpr
            let rb ← expectTok .rbracket "']'"
            parsePostfixLoop (.subslice (Span.of e.span.start rb.stop) e lo hi)
          | _ => do
            let rb ← expectTok .rbracket "']'"
            parsePostfixLoop (.index (Span.of e.span.start rb.stop) e lo)
      | .lparen =>
        failWith (Span.of e.span.start t.span.stop) (.unsupportedForm "function call")
      | _ => pure e
    | none => pure e

  partial def parsePrimary : P Expr := do
    match ← peek? with
    | none => failEnd "expression"
    | some t =>
      match t.kind with
      | .intLit v => do
        advance
        pure (.intLit t.span v)
      | .kwTrue => do
        advance
        pure (.boolLit t.span true)
      | .kwFalse => do
        advance
        pure (.boolLit t.span false)
      | .ident n =>
        if isReserved n then failWith t.span (.unsupportedKeyword n)
        else do
          advance
          pure (Expr.var t.span n)
      | .lparen => do
        advance
        let e ← parseExpr
        let _ ← expectTok .rparen "')'"
        pure e
      | .at => parseBuiltin
      | .minus => failWith t.span (.unsupportedOperator "-")
      | k =>
        match unsupportedOpOf k with
        | some op => failWith t.span (.unsupportedOperator op)
        | none => failWith t.span (.unexpectedToken "expression" k.text)

  partial def parseBuiltin : P Expr := do
    let atTok ← expectTok .at "'@'"
    match ← peek? with
    | none => failEnd "builtin name"
    | some t =>
      match t.kind with
      | .ident n =>
        if n = "as" then do
          advance
          let _ ← expectTok .lparen "'('"
          let ty ← parseTy
          let _ ← expectTok .comma "','"
          let e ← parseExpr
          let rp ← expectTok .rparen "')'"
          pure (.ascribe (Span.of atTok.start rp.stop) ty e)
        else if n = "intCast" then do
          advance
          let _ ← expectTok .lparen "'('"
          let e ← parseExpr
          let rp ← expectTok .rparen "')'"
          pure (.intCast (Span.of atTok.start rp.stop) e)
        else
          failWith (Span.of atTok.start t.span.stop) (.unsupportedBuiltin ("@" ++ n))
      | k => failWith t.span (.unexpectedToken "builtin name" k.text)

end

/-- Parse a parameter list's tail, after its first parameter. -/
partial def parseParamsMore (acc : Array Param) : P (Array Param) := do
  let p ← parseParam
  let acc := acc.push p
  match ← peek? with
  | some t =>
    if t.kind == .comma then do
      advance
      parseParamsMore acc
    else pure acc
  | none => failEnd "')'"

/-- Parse a parameter list's interior, after the opening `(`. -/
partial def parseParams : P (Array Param) := do
  match ← peek? with
  | none => failEnd "')'"
  | some t =>
    if t.kind == .rparen then pure #[]
    else parseParamsMore #[]

/-- Parse a function declaration. -/
partial def parseFunc : P Func := do
  let fnSpan ← expectTok .kwFn "fn"
  let (name, _) ← expectIdent
  let _ ← expectTok .lparen "'('"
  let params ← parseParams
  let _ ← expectTok .rparen "')'"
  let retTy ← parseTy
  let body ← parseBlock
  pure { name := name, params := params, retTy := retTy, body := body,
         span := Span.of fnSpan.start body.span.stop }

/-- Parse top-level declarations until the input is exhausted. -/
partial def parseModuleAux (funcs : Array Func) : P (Array Func) := do
  match ← peek? with
  | none => pure funcs
  | some t =>
    match t.kind with
    | .kwFn => parseModuleAux (funcs.push (← parseFunc))
    | .ident n =>
      if isReserved n then failWith t.span (.unsupportedKeyword n)
      else failWith t.span (.unsupportedForm "top-level declaration")
    | _ => failWith t.span (.unsupportedForm "top-level declaration")

/-- Parse a module: zero or more functions, whole input consumed. -/
partial def parseModule : P Module := do
  let funcs ← parseModuleAux #[]
  let s ← get
  pure { funcs := funcs, span := Span.of 0 s.srcStop }

end Parser

/-- The UTF-8 byte length of a source string. -/
def byteLength (src : String) : Nat :=
  src.toList.foldl (fun n c => n + Lexer.charBytes c) 0

/-- Parse a Zig source text into a span-carrying surface AST. -/
def parse (src : String) : Except ParseError Module :=
  match Lexer.lex src with
  | .error e => .error e
  | .ok toks =>
    let st : PState := { toks := toks, pos := 0, srcStop := byteLength src }
    match Parser.parseModule.run st with
    | .error e => .error e
    | .ok (m, _) => .ok m

end Zigolean.Surface
