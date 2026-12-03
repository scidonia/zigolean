/-
The Lean side of the differential suite.

The executed body is the recorded entry body of `pushRecModule` at
`pushRecEnv`'s five bindings: the surface counterpart of the configuration the
writer theorem states. The source-binding check ties the evaluated bytes to the
same four extracted lines the stock-Zig harness compiles. One observation line
is printed per `differential/cases.tsv` row, in the grammar
`differential/README.md` records.
-/
import Zigolean.Writer.PushRecSource
import Zigolean.Writer.PushRecDefs
import Zigolean.JsonSurface.Writer.Fixture
import Zigolean.JsonSurface.DenoteExt.Machine
import Zigolean.JsonSurface.DenoteExt.Core

namespace Differential

open Zigolean.Core
open Zigolean.Semantics.Model
open Zigolean.JsonSurface.Writer
open Zigolean.JsonSurface.DenoteExt
open Zigolean.Writer (pushRecSrc pushRecModule pushRecEnv)

/-! ## Hex and table parsing -/

def hexChars : List Char :=
  ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'a', 'b', 'c', 'd', 'e', 'f']

def hexDigit (n : Nat) : Char := hexChars.getD (n % 16) '0'

/-- Sixteen lowercase hex digits, zero padded. -/
def hex16 (v : Nat) : String :=
  String.ofList (List.map (fun i => hexDigit (v / 16 ^ (15 - i))) (List.range 16))

def hexVal? (c : Char) : Option Nat :=
  let n := c.toNat
  if 48 ≤ n ∧ n ≤ 57 then some (n - 48)
  else if 97 ≤ n ∧ n ≤ 102 then some (n - 97 + 10)
  else if 65 ≤ n ∧ n ≤ 70 then some (n - 65 + 10)
  else none

def hexNat? (s : String) : Option Nat :=
  match s.toList with
  | '0' :: 'x' :: rest =>
      rest.foldl (fun acc c => acc.bind (fun a => (hexVal? c).map (fun d => a * 16 + d)))
        (some 0)
  | _ => s.toNat?

def joinComma : List String → String
  | [] => ""
  | [x] => x
  | x :: rest => x ++ "," ++ joinComma rest

structure Case where
  name : String
  tag : Nat
  start : Nat
  stop : Nat
  count0 : Nat
  capacity : Nat
  prefixWords : List Nat
  kind : String
  reason : String

def parseCase (line : String) : Option Case :=
  match line.splitOn "\t" with
  | [name, tagS, startS, stopS, countS, capS, prefixS, kind, reason] =>
      let prefix? :=
        if prefixS = "-" then some [] else List.mapM hexNat? (prefixS.splitOn ",")
      match tagS.toNat?, startS.toNat?, stopS.toNat?, countS.toNat?, capS.toNat?, prefix? with
      | some tag, some start, some stop, some count0, some capacity, some prefWs =>
          some { name := name, tag := tag, start := start, stop := stop,
                 count0 := count0, capacity := capacity, prefixWords := prefWs,
                 kind := kind, reason := reason }
      | _, _, _, _, _, _ => none
  | _ => none

def parseTable (text : String) : Option (List Case) :=
  let rows := (text.splitOn "\n").filter (fun l => l ≠ "" && (l.startsWith "#") = false)
  let rows := rows.filter (fun l => (l.splitOn "\t").headD "" ≠ "name")
  List.mapM parseCase rows

/-! ## The writer domain, checked before any heap exists -/

def domainReason (tag start stop count0 capacity : Nat) : String :=
  if count0 ≥ capacity then "room"
  else if tag ≥ 16 ∨ start ≥ 2 ^ 30 ∨ stop ≥ 2 ^ 30 then "field-bound"
  else if ¬ start < stop then "span"
  else "-"

def checkCase (c : Case) : Option String :=
  if c.capacity ≠ 8 then
    some s!"error case={c.name}: capacity {c.capacity}, want 8"
  else
    let reason := domainReason c.tag c.start c.stop c.count0 c.capacity
    if c.kind = "defined" then
      if reason ≠ "-" then
        some s!"error case={c.name}: declared defined, domain says {reason}"
      else if c.reason ≠ "-" then
        some s!"error case={c.name}: defined row reason {c.reason}, want -"
      else if c.prefixWords.length ≠ c.count0 then
        some s!"error case={c.name}: {c.prefixWords.length} prefix words, count0 {c.count0}"
      else none
    else if c.kind = "excluded" then
      if reason = "-" then
        some s!"error case={c.name}: declared excluded, domain says defined"
      else if c.reason ≠ reason then
        some s!"error case={c.name}: reason {c.reason}, domain says {reason}"
      else none
    else some s!"error case={c.name}: kind {c.kind}"

/-! ## The heap, the descriptors, and the reads -/

def canary : Nat := 0xdeadbeefcafef00d
def guardA : Nat := 0xaaaaaaaaaaaaaaaa
def guardB : Nat := 0xbbbbbbbbbbbbbbbb
def guardC : Nat := 0xcccccccccccccccc
def guardD : Nat := 0xdddddddddddddddd

def wordByte (w : Nat) (j : Nat) : UInt8 := UInt8.ofNat (w >>> (8 * j))

def allocOfWords (ws : List Nat) : Alloc :=
  { extent := ws.length * 8
    bytes := fun i => wordByte (ws.getD (i / 8) 0) (i % 8)
    init := fun _ => true }

def recPtr : PtrDesc :=
  { alloc := 0, offset := 0, elem := .u64, isConst := false, many := true }

def cntPtr : PtrDesc :=
  { alloc := 1, offset := 16, elem := .u64, isConst := false, many := false }

def framePtr : PtrDesc :=
  { alloc := 1, offset := 0, elem := .u64, isConst := false, many := true }

def readWord (p : PtrDesc) (h : Heap) (i : Nat) : Except String Nat :=
  match Ptr.read? p h i with
  | .ok w => .ok w
  | .error _ => .error s!"pointer read failed at element {i}"

def readWords (p : PtrDesc) (h : Heap) (is : List Nat) : Except String (List Nat) :=
  List.mapM (readWord p h) is

def readState (h : Heap) : Except String (List Nat × List Nat × List Nat) :=
  (readWords recPtr h (List.range 8)) >>= (fun words =>
    (readWords framePtr h [0, 1, 3, 4]) >>= (fun guards =>
      (readWords cntPtr h [0]) >>= (fun counts =>
        pure (words, guards, counts))))

/-! ## Running one case -/

def runDefined (c : Case) : IO (Except String String) := do
  let tapeWords := (c.prefixWords ++ List.replicate (8 - c.count0) canary).take 8
  let tape := allocOfWords tapeWords
  let frame := allocOfWords [guardA, guardB, c.count0, guardC, guardD]
  let heap := Heap.setAlloc (Heap.setAlloc Heap.empty 0 tape) 1 frame
  let env := pushRecEnv recPtr cntPtr c.tag c.start c.stop
  match finalConfig? env heap 200 pushRecModule with
  | none => pure (.error s!"error case={c.name}: module does not denote")
  | some sc =>
      match outcomeS sc with
      | .halted =>
          match readState sc.heap with
          | .error e => pure (.error s!"error case={c.name}: {e}")
          | .ok (words, guards, counts) =>
              match counts with
              | [count] =>
                  pure (.ok (s!"case\t{c.name}\tdefined\toutcome=halted\tcount={count}\twords=" ++
                    joinComma (List.map (fun w => "0x" ++ hex16 w) words) ++ "\tframe=" ++
                    joinComma (List.map (fun w => "0x" ++ hex16 w) guards)))
              | _ => pure (.error s!"error case={c.name}: count read shape")
      | .returned _ => pure (.error s!"error case={c.name}: outcome returned")
      | .faulted _ => pure (.error s!"error case={c.name}: outcome faulted")
      | .exhausted => pure (.error s!"error case={c.name}: outcome exhausted")

def runMain : IO Unit := do
  let src ← IO.FS.readFile "differential/zig/generated/pushrec_body.txt"
  if src ≠ pushRecSrc then
    IO.eprintln "lean source differs from pinned extraction"
    IO.Process.exit 1
  let text ← IO.FS.readFile "differential/cases.tsv"
  match parseTable text with
  | none =>
      IO.eprintln "error: cannot parse differential/cases.tsv"
      IO.Process.exit 1
  | some cases =>
      for c in cases do
        match checkCase c with
        | some e =>
            IO.eprintln e
            IO.Process.exit 1
        | none => pure ()
      for c in cases do
        let reason := domainReason c.tag c.start c.stop c.count0 c.capacity
        if reason = "-" then
          let r ← runDefined c
          match r with
          | .error e =>
              IO.eprintln e
              IO.Process.exit 1
          | .ok line => IO.println line
        else
          IO.println s!"case\t{c.name}\texcluded\t{reason}"

end Differential

/-- Entry point for `lake env lean --run`. -/
def main : IO Unit := Differential.runMain
