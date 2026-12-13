/-
Runtime values, their carried types, and the local environment of the subset.

A value carries the type information the semantics needs to interpret it:
scalars know their signedness and width, slices and pointers know their element
type, optionals know their payload type, and error unions, enums, and structs
carry their full `Ty`. Aggregate values live in locals; aggregate *memory*
layout is a `LayoutTable` fact, not a modeled byte layout.
-/

import Zigolean.Core.Basic
import Zigolean.Theory.ZigSubset.Syntax

namespace Zigolean.Theory.ZigSubset

open Zigolean.Core (SliceDesc PtrDesc AccessMode)

/-! ## Scalar values -/

/-- A scalar runtime value. An integer payload is an in-range unsigned bit
pattern; a signed value's interpretation is outside the modeled arithmetic
(subset arithmetic is unsigned, and signed integers cross only the extern ABI). -/
inductive SVal where
  | unit
  | bool (b : Bool)
  | int (signed : Bool) (bits : Nat) (v : Nat)
  | f64 (bits : UInt64)
deriving Repr, BEq, DecidableEq

namespace SVal

/-- Build a scalar of a type from a natural number. `bool` maps nonzero to
`true`; an integer requires the bit pattern to fit its width; every other type
is rejected. -/
def ofIntAt? (t : Ty) (n : Nat) : Option SVal :=
  match t with
  | .bool => if n ≤ 1 then some (.bool (decide (n ≠ 0))) else none
  | .int s b => if n < 2 ^ b then some (.int s b n) else none
  | _ => none

end SVal

/-! ## Runtime values -/

/-- A runtime value. `slice`/`manyPtr`/`singlePtr` pair the byte-oriented model
descriptor with the logical element type, because the descriptor's own
`Core.Ty` cannot express the fast path's struct and opaque element types.
`err`/`ok` carry the full error-union type, so `Val.ty?` is total. -/
instance : BEq AccessMode where
  beq a b :=
    match a, b with
    | .readOnly, .readOnly => true
    | .writable, .writable => true
    | _, _ => false

instance : BEq SliceDesc where
  beq a b :=
    a.alloc == b.alloc && a.offset == b.offset && a.length == b.length && a.mode == b.mode

instance : BEq PtrDesc where
  beq a b :=
    a.alloc == b.alloc && a.offset == b.offset && a.elem == b.elem &&
      a.isConst == b.isConst && a.many == b.many

inductive Val where
  | scalar (v : SVal)
  | slice (d : SliceDesc) (elem : Ty)
  | manyPtr (d : PtrDesc) (elem : Ty)
  | singlePtr (d : PtrDesc) (elem : Ty)
  | opt (elem : Ty) (v : Option Val)
  | array (elem : Ty) (elems : List Val)
  | err (ty : Ty) (name : Nat)
  | ok (ty : Ty) (v : Val)
  | enum (ty : Ty) (variant : String) (n : Nat)
  | strct (ty : Ty) (fields : List (String × Val))
  | fnPtr (ty : Ty) (fid : Nat)
deriving Repr, BEq

namespace Val

/-- The carried type of a value. Function pointers carry their signature type;
every other constructor carries enough to return its `Ty`. -/
def ty? : Val → Option Ty
  | .scalar .unit => some .unit
  | .scalar (.bool _) => some .bool
  | .scalar (.int s b _) => some (.int s b)
  | .scalar (.f64 _) => some .f64
  | .slice d e => some (.slice (decide (d.mode = .readOnly)) e)
  | .manyPtr d e => some (.manyPtr d.isConst e)
  | .singlePtr d e => some (.ptr d.isConst e)
  | .opt e _ => some (.optional e)
  | .array e elems => some (.array elems.length e)
  | .err t _ => some t
  | .ok t _ => some t
  | .enum t _ _ => some t
  | .strct t _ => some t
  | .fnPtr t _ => some t

/-- Build an integer value at a type. -/
def ofIntAt? (t : Ty) (n : Nat) : Option Val :=
  (SVal.ofIntAt? t n).map Val.scalar

/-- The natural reading of an integer scalar. -/
def asNat? : Val → Option Nat
  | .scalar (.int _ _ n) => some n
  | .scalar (.bool b) => some (if b then 1 else 0)
  | _ => none

/-- The boolean reading of a boolean scalar. -/
def asBool? : Val → Option Bool
  | .scalar (.bool b) => some b
  | _ => none

/-- The payload of a `some` optional, if the value is one. -/
def asOpt? : Val → Option (Option Val)
  | .opt _ v => some v
  | _ => none

/-- The error name of an error value. -/
def asErr? : Val → Option Nat
  | .err _ n => some n
  | _ => none

/-- The payload of a successful error union, if the value is one. -/
def asOk? : Val → Option Val
  | .ok _ v => some v
  | _ => none

/-- The elements of an array value. -/
def asArray? : Val → Option (List Val)
  | .array _ elems => some elems
  | _ => none

/-- A field read from a struct value. -/
def field? (v : Val) (name : String) : Option Val :=
  match v with
  | .strct _ fields => lookupPair? fields name
  | _ => none

/-- The carried type of a value equals `t`. -/
def hasTy (v : Val) (t : Ty) : Bool := v.ty? == some t

end Val

/-- Integer construction has the requested type. This is the type-discipline
fact arithmetic and the explicit integer casts use. -/
theorem Val.ofIntAt?_ty {t : Ty} {n : Nat} {s : Bool} {b : Nat}
    (ht : t = .int s b) (hn : n < 2 ^ b) :
    (Val.ofIntAt? t n).bind Val.ty? = some (some t) := by
  subst ht
  simp [Val.ofIntAt?, SVal.ofIntAt?, Val.ty?, hn]

/-! ## Local environments -/

/-- A local binding: identifier, value, and mutability. -/
structure Binding where
  id  : LocalId
  val : Val
  «mut» : Mutability
deriving Repr, BEq

/-- The local environment, innermost binding first. -/
abbrev Env := List Binding

namespace Env

inductive Error where
  | unbound (x : LocalId)
  | constAssign (x : LocalId)
deriving Repr, DecidableEq

def lookup : Env → LocalId → Option Binding
  | [], _ => none
  | b :: bs, x => if b.id = x then some b else lookup bs x

/-- Replace the value of a mutable binding. -/
def assign? : Env → LocalId → Val → Except Error Env
  | [], x, _ => .error (.unbound x)
  | b :: bs, x, v =>
      if b.id = x then
        if b.«mut» = .var then .ok ({ b with val := v } :: bs)
        else .error (.constAssign x)
      else
        match assign? bs x v with
        | .ok bs' => .ok (b :: bs')
        | .error e => .error e

/-- Drop the first binding of an identifier, ending its scope. -/
def drop : Env → LocalId → Env
  | [], _ => []
  | b :: bs, x => if b.id = x then bs else b :: drop bs x

/-- Bind a fresh local at the front. -/
def push (b : Binding) (l : Env) : Env := b :: l

/-- The parameter environment of a call, binding the arguments positionally as
immutable locals. -/
def ofParams (ps : List Param) (args : List Val) : Env :=
  (ps.zip args).map (fun (p, v) => ⟨p.id, v, .const⟩)

end Env

end Zigolean.Theory.ZigSubset
