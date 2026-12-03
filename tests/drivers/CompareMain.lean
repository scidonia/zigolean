/-
Reference driver: parses and elaborates each admitted fixture under
`tests/fixtures/compare`, executes it on every shared input class, and prints
one comparison line per fixture and class. It then parses each rejection
fixture under `tests/fixtures/reject` and prints its phase and closed error
tag.

Run from the repository root:
  lake env lean --run tests/drivers/CompareMain.lean
-/

import Zigolean.Surface.Parser
import Zigolean.Elab.Basic
import Zigolean.Semantics.Exec.Interp

open Zigolean
open Zigolean.Semantics.Exec
open Zigolean.Semantics.Model

namespace Z7Compare

/-- The closed parse-error tag: constructor name, then each payload after a
colon in constructor order. -/
def tagParse : Surface.ParseErrorKind → String
  | .unexpectedEnd expected => s!"unexpectedEnd:{expected}"
  | .unexpectedToken expected found => s!"unexpectedToken:{expected}:{found}"
  | .unsupportedOperator op => s!"unsupportedOperator:{op}"
  | .unsupportedKeyword keyword => s!"unsupportedKeyword:{keyword}"
  | .unsupportedLiteral cls => s!"unsupportedLiteral:{cls}"
  | .unsupportedType what => s!"unsupportedType:{what}"
  | .unsupportedBuiltin name => s!"unsupportedBuiltin:{name}"
  | .unsupportedField field => s!"unsupportedField:{field}"
  | .unsupportedForm form => s!"unsupportedForm:{form}"
  | .invalidAssignmentTarget found => s!"invalidAssignmentTarget:{found}"
  | .chainedComparison op => s!"chainedComparison:{op}"

/-- A core type rendered for a tag payload. -/
def tyName : Core.Ty → String
  | .bool => "bool"
  | .u8 => "u8"
  | .u32 => "u32"
  | .u64 => "u64"
  | .usize => "usize"
  | .sliceConstU8 => "[]const u8"
  | .sliceU8 => "[]u8"
  | .manyPtr isConst elem =>
      (if isConst then "[*]const " else "[*]") ++ tyName elem
  | .ptr isConst elem =>
      (if isConst then "*const " else "*") ++ tyName elem

/-- A position requirement rendered for a tag payload. -/
def tyReqName : Core.TyReq → String
  | .any => "any"
  | .scalar => "scalar"
  | .unsigned => "unsigned"
  | .slice => "slice"
  | .readableSlice => "readableSlice"
  | .writableSlice => "writableSlice"

/-- The closed elaboration-error tag: constructor name, then each payload
after a colon in constructor order. -/
def tagElab : Elab.ElabErrorKind → String
  | .unboundName name => s!"unboundName:{name}"
  | .duplicateBinding name => s!"duplicateBinding:{name}"
  | .reservedBinding name => s!"reservedBinding:{name}"
  | .immutableWrite name => s!"immutableWrite:{name}"
  | .readonlyStore => "readonlyStore"
  | .nonStoreTarget => "nonStoreTarget"
  | .typeMismatch expected actual => s!"typeMismatch:{tyName expected}:{tyName actual}"
  | .operandNotAdmitted req actual =>
      s!"operandNotAdmitted:{tyReqName req}:{tyName actual}"
  | .coercionRejected f t => s!"coercionRejected:{tyName f}:{tyName t}"
  | .literalOutOfRange value to => s!"literalOutOfRange:{value}:{tyName to}"
  | .literalNeedsType => "literalNeedsType"
  | .literalAtNonInteger to => s!"literalAtNonInteger:{tyName to}"
  | .castNeedsExpected => "castNeedsExpected"
  | .nonScalarResult actual => s!"nonScalarResult:{tyName actual}"
  | .nonTerminatingBody => "nonTerminatingBody"
  | .multipleFunctions => "multipleFunctions"
  | .noFunction => "noFunction"

/-- One input class: its name and its decimal byte values. -/
structure ClassRow where
  name : String
  bytes : List UInt8

/-- Parse a comma-separated decimal byte list; an empty text is the empty
class. -/
def parseClassBytes (text : String) : IO (List UInt8) := do
  if text.isEmpty then
    return []
  else
    text.splitOn "," |>.mapM fun part => do
      match part.toNat? with
      | some n =>
          if n ≤ 255 then pure (UInt8.ofNat n)
          else throw (IO.userError s!"byte out of range: {part}")
      | none => throw (IO.userError s!"malformed byte: {part}")

/-- Read `tests/fixtures/inputs.tsv`, one class per line. -/
def readClasses : IO (Array ClassRow) := do
  let text ← IO.FS.readFile "tests/fixtures/inputs.tsv"
  let lines := (text.splitOn "\n").filter (· ≠ "")
  let rows ← lines.mapM fun line => do
    match line.splitOn "\t" with
    | [name, bytesText] => pure (⟨name, ← parseClassBytes bytesText⟩ : ClassRow)
    | _ => throw (IO.userError s!"malformed class row: {line}")
  return rows.toArray

/-- The `.zig` stems in a directory, sorted, independent of directory order. -/
def zigStems (dir : String) : IO (Array String) := do
  let entries ← System.FilePath.readDir dir
  let names := entries.filterMap fun e =>
    if e.fileName.endsWith ".zig" then
      some ((e.fileName.take (e.fileName.length - 4)).toString)
    else
      none
  return names.qsort (· < ·)

/-- Build the heap and locals for one class and run the elaborated body. -/
def runOne (f : Core.Func) (stem : String) (row : ClassRow) : IO String := do
  let n := row.bytes.length
  let byteAt := fun i => row.bytes.getD i 0
  let mut heap := Heap.empty
  let mut env : Env := []
  let mut idx : Nat := 0
  for p in f.params do
    match p.ty with
    | .sliceConstU8 =>
        let a : Alloc := ⟨n, byteAt, fun _ => true⟩
        heap := heap.setAlloc idx a
        env := (⟨p.id, Value.slice ⟨idx, 0, n, .readOnly⟩, .const⟩ : Binding) :: env
    | .sliceU8 =>
        let a : Alloc := ⟨n, byteAt, fun _ => true⟩
        heap := heap.setAlloc idx a
        env := (⟨p.id, Value.slice ⟨idx, 0, n, .writable⟩, .const⟩ : Binding) :: env
    | t =>
        match Value.ofNatAt t 0 with
        | some v => env := (⟨p.id, v, .const⟩ : Binding) :: env
        | none => throw (IO.userError s!"{stem}: cannot initialize parameter {p.id}")
    idx := idx + 1
  let res := interp 100000 (Config.initial env heap f.body)
  let ret ← match res.outcome with
    | .returned v =>
        match v.toNat? with
        | some k => pure (toString k)
        | none => throw (IO.userError s!"{stem}/{row.name}: non-scalar return value")
    | .halted => pure "halted"
    | .faulted _ => pure "faulted"
    | .exhausted => pure "exhausted"
  let mut fields := ""
  let mut pos : Nat := 0
  for p in f.params do
    match p.ty with
    | .sliceConstU8 | .sliceU8 =>
        let bs := (List.range n).map fun j =>
          match res.byteAt? pos j with
          | some b => toString b.toNat
          | none => "?"
        fields := fields ++ s!"\tp{pos}={String.intercalate "," bs}"
    | _ => pure ()
    pos := pos + 1
  return s!"{stem}\t{row.name}\tret={ret}{fields}"

/-- Emit the comparison lines for every admitted fixture. -/
def runCompare (classes : Array ClassRow) : IO Unit := do
  let stems ← zigStems "tests/fixtures/compare"
  for stem in stems do
    let src ← IO.FS.readFile s!"tests/fixtures/compare/{stem}.zig"
    let mod ← match Surface.parse src with
      | .ok m => pure m
      | .error e => throw (IO.userError s!"{stem}: parse failed: {tagParse e.kind}")
    let f ← match Elab.elaborate mod with
      | .ok f => pure f
      | .error e => throw (IO.userError s!"{stem}: elaborate failed: {tagElab e.kind}")
    for row in classes do
      IO.println (← runOne f stem row)

/-- Emit one rejection line per rejection fixture. -/
def runReject : IO Unit := do
  let stems ← zigStems "tests/fixtures/reject"
  for stem in stems do
    let src ← IO.FS.readFile s!"tests/fixtures/reject/{stem}.zig"
    match Surface.parse src with
    | .error e => IO.println s!"reject\t{stem}\tparse\t{tagParse e.kind}"
    | .ok mod =>
        match Elab.elaborate mod with
        | .error e => IO.println s!"reject\t{stem}\telab\t{tagElab e.kind}"
        | .ok _ => IO.println s!"reject\t{stem}\taccepted\taccepted"

end Z7Compare

def main : IO Unit := do
  let classes ← Z7Compare.readClasses
  Z7Compare.runCompare classes
  Z7Compare.runReject
