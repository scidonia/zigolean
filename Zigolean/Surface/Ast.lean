/-
The span-carrying surface AST.

Every node carries the half-open byte span of the source text it was parsed
from. The AST records syntax only: no name resolution, mutability check, type
check, or coercion check happens here.
-/

import Zigolean.Surface.Span

namespace Zigolean.Surface

/-- An admitted type. -/
inductive Ty where
  | bool (span : Span)
  | u8 (span : Span)
  | u32 (span : Span)
  | u64 (span : Span)
  | usize (span : Span)
  /-- A byte slice, `[]const u8` when `isConst` and `[]u8` otherwise. -/
  | slice (span : Span) (isConst : Bool) (elem : Ty)
  deriving Repr, BEq, DecidableEq

namespace Ty

/-- The source span of a type. -/
def span : Ty → Span
  | .bool s => s
  | .u8 s => s
  | .u32 s => s
  | .u64 s => s
  | .usize s => s
  | .slice s _ _ => s

end Ty

/-- An admitted binary operator. -/
inductive BinOp where
  | eq
  | ne
  | lt
  | le
  | gt
  | ge
  | add
  | addWrap
  | sub
  deriving Repr, BEq, DecidableEq

/-- An admitted expression. -/
inductive Expr where
  | intLit (span : Span) (value : Nat)
  | boolLit (span : Span) (value : Bool)
  | var (span : Span) (name : String)
  | bin (span : Span) (op : BinOp) (lhs rhs : Expr)
  | len (span : Span) (e : Expr)
  | index (span : Span) (e : Expr) (idx : Expr)
  | subslice (span : Span) (e : Expr) (lo hi : Expr)
  | ascribe (span : Span) (ty : Ty) (e : Expr)
  | intCast (span : Span) (e : Expr)
  deriving Repr, BEq, DecidableEq

namespace Expr

/-- The source span of an expression. -/
def span : Expr → Span
  | .intLit s _ => s
  | .boolLit s _ => s
  | .var s _ => s
  | .bin s _ _ _ => s
  | .len s _ => s
  | .index s _ _ => s
  | .subslice s _ _ _ => s
  | .ascribe s _ _ => s
  | .intCast s _ => s

end Expr

/-- The target of an assignment. -/
inductive LValue where
  /-- A local variable assignment, `x = e`. -/
  | local (span : Span) (name : String)
  /-- A byte store, `base[index] = e`. `base` is the receiver expression,
  which may be a subsliced view. -/
  | byteStore (span : Span) (base : Expr) (index : Expr)
  deriving Repr, BEq, DecidableEq

namespace LValue

/-- The source span of an assignment target. -/
def span : LValue → Span
  | .local s _ => s
  | .byteStore s _ _ => s

end LValue

mutual
  /-- An admitted statement. -/
  inductive Stmt where
    | letConst (span : Span) (name : String) (ty : Option Ty) (init : Expr)
    | letVar (span : Span) (name : String) (ty : Option Ty) (init : Expr)
    | assign (span : Span) (lhs : LValue) (value : Expr)
    | nestedBlock (body : Block)
    | ifThen (span : Span) (cond : Expr) (thenB : Block) (elseB : Option Block)
    | whileLoop (span : Span) (cond : Expr) (body : Block)
    | ret (span : Span) (value : Expr)
    deriving Repr, BEq

  /-- A brace-delimited sequence of statements. -/
  inductive Block where
    | mk (stmts : Array Stmt) (span : Span)
    deriving Repr, BEq
end

namespace Block

/-- The statements of a block, in source order. -/
def stmts : Block → Array Stmt
  | .mk ss _ => ss

/-- The source span of a block, from `{` through `}`. -/
def span : Block → Span
  | .mk _ s => s

end Block

namespace Stmt

/-- The source span of a statement. -/
def span : Stmt → Span
  | .letConst s _ _ _ => s
  | .letVar s _ _ _ => s
  | .assign s _ _ => s
  | .nestedBlock b => b.span
  | .ifThen s _ _ _ => s
  | .whileLoop s _ _ => s
  | .ret s _ => s

end Stmt

/-- A function parameter. -/
structure Param where
  name : String
  ty : Ty
  span : Span
  deriving Repr, BEq

/-- A function declaration. -/
structure Func where
  name : String
  params : Array Param
  retTy : Ty
  body : Block
  span : Span
  deriving Repr, BEq

/-- A parsed module: a sequence of functions covering the whole input. -/
structure Module where
  funcs : Array Func
  span : Span
  deriving Repr, BEq

end Zigolean.Surface
