/-
The comparer for the differential suite.

It reads the shared case table and the two observation streams and recomputes
the expected observation with its own `recordWord` (not the library's
`packedWord`), so the model's definition is not the oracle. The first
difference prints a `mismatch` line and exits 1.
-/
namespace DifferentialCompare

def hexChars : List Char :=
  ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'a', 'b', 'c', 'd', 'e', 'f']

def hexDigit (n : Nat) : Char := hexChars.getD (n % 16) '0'

def hex16 (v : Nat) : String :=
  String.ofList (List.map (fun i => hexDigit (v / 16 ^ (15 - i))) (List.range 16))

def hexVal? (c : Char) : Option Nat :=
  let n := c.toNat
  if 48 ≤ n ∧ n ≤ 57 then some (n - 48)
  else if 97 ≤ n ∧ n ≤ 102 then some (n - 97 + 10)
  else if 65 ≤ n ∧ n ≤ 70 then some (n - 65 + 10)
  else none

/-- A digit the observation grammar admits: `0-9` or `a-f`, lowercase only. -/
def lowerHex? (c : Char) : Option Nat :=
  let n := c.toNat
  if 48 ≤ n ∧ n ≤ 57 then some (n - 48)
  else if 97 ≤ n ∧ n ≤ 102 then some (n - 97 + 10)
  else none

def hexNat? (s : String) : Option Nat :=
  match s.toList with
  | '0' :: 'x' :: rest =>
      rest.foldl (fun acc c => acc.bind (fun a => (hexVal? c).map (fun d => a * 16 + d)))
        (some 0)
  | _ => s.toNat?

def recordWord (tag start stop : Nat) : Nat := tag ||| (start <<< 4) ||| (stop <<< 34)

def canary : Nat := 0xdeadbeefcafef00d

def frameGuards : List Nat :=
  [0xaaaaaaaaaaaaaaaa, 0xbbbbbbbbbbbbbbbb, 0xcccccccccccccccc, 0xdddddddddddddddd]

structure Case where
  name : String
  tag : Nat
  start : Nat
  stop : Nat
  count0 : Nat
  capacity : Nat
  prefixWords : List Nat

def parseCase (line : String) : Option Case :=
  match line.splitOn "\t" with
  | [name, tagS, startS, stopS, countS, capS, prefixS, _, _] =>
      let prefix? :=
        if prefixS = "-" then some [] else List.mapM hexNat? (prefixS.splitOn ",")
      match tagS.toNat?, startS.toNat?, stopS.toNat?, countS.toNat?, capS.toNat?, prefix? with
      | some tag, some start, some stop, some count0, some capacity, some prefWs =>
          some { name := name, tag := tag, start := start, stop := stop,
                 count0 := count0, capacity := capacity, prefixWords := prefWs }
      | _, _, _, _, _, _ => none
  | _ => none

def parseTable (text : String) : Option (List Case) :=
  let rows := (text.splitOn "\n").filter (fun l => l ≠ "" && (l.startsWith "#") = false)
  let rows := rows.filter (fun l => (l.splitOn "\t").headD "" ≠ "name")
  List.mapM parseCase rows

def domainReason (tag start stop count0 capacity : Nat) : String :=
  if count0 ≥ capacity then "room"
  else if tag ≥ 16 ∨ start ≥ 2 ^ 30 ∨ stop ≥ 2 ^ 30 then "field-bound"
  else if ¬ start < stop then "span"
  else "-"

inductive Line where
  | defined (name : String) (outcome : String) (count : Nat) (words guards : List Nat)
  | excluded (name : String) (reason : String)

/-- A grammar word: exactly `0x` and sixteen lowercase hex digits. -/
def parseWord (s : String) : Option Nat :=
  match s.toList with
  | '0' :: 'x' :: rest =>
      if rest.length == 16 &&
          rest.foldl (fun ok c => ok && (lowerHex? c).isSome) true then
        rest.foldl (fun acc c => acc.bind (fun a => (lowerHex? c).map (fun d => a * 16 + d)))
          (some 0)
      else none
  | _ => none

def parseWordList (s : String) : Option (List Nat) := List.mapM parseWord (s.splitOn ",")

def parseLine (s : String) : Option Line :=
  match s.splitOn "\t" with
  | ["case", name, "defined", outcome, countS, wordsS, frameS] =>
      let count? :=
        match countS.splitOn "=" with
        | ["count", n] => n.toNat?
        | _ => none
      let words? :=
        match wordsS.splitOn "=" with
        | ["words", ws] =>
            match parseWordList ws with
            | some ws => if ws.length = 8 then some ws else none
            | none => none
        | _ => none
      let guards? :=
        match frameS.splitOn "=" with
        | ["frame", gs] =>
            match parseWordList gs with
            | some gs => if gs.length = 4 then some gs else none
            | none => none
        | _ => none
      match count?, words?, guards? with
      | some count, some words, some guards => some (.defined name outcome count words guards)
      | _, _, _ => none
  | ["case", name, "excluded", reason] => some (.excluded name reason)
  | _ => none

def fail (msg : String) : IO Unit := do
  IO.println msg
  IO.Process.exit 1

def mismatch (kind name : String) (idx observed expected : Nat) : IO Unit :=
  fail s!"mismatch kind={kind} case={name} index={idx} observed=0x{hex16 observed} expected=0x{hex16 expected}"

def checkLineEq (name leanLine zigLine : String) : IO Unit := do
  if leanLine ≠ zigLine then
    fail s!"error: runners disagree on case {name}: lean={leanLine} zig={zigLine}"

def checkDefined (controlWord : Option String) (c : Case) (name : String)
    (outcome : String) (count : Nat) (words guards : List Nat) : IO Unit := do
  if outcome ≠ "outcome=halted" then
    fail s!"mismatch kind=outcome case={name} index=0 observed=0x0000000000000000 expected=0x0000000000000000"
  if count ≠ c.count0 + 1 then
    mismatch "count" name 0 count (c.count0 + 1)
  for i in List.range c.count0 do
    let expected := c.prefixWords.getD i 0
    let observed := words.getD i 0
    if observed ≠ expected then mismatch "prefix" name i observed expected
  let wantSlot :=
    match controlWord with
    | some target =>
        if target = c.name then recordWord c.tag c.start c.stop + 1
        else recordWord c.tag c.start c.stop
    | none => recordWord c.tag c.start c.stop
  let gotSlot := words.getD c.count0 0
  if gotSlot ≠ wantSlot then mismatch "slot" name c.count0 gotSlot wantSlot
  for i in List.range 8 do
    if i > c.count0 then
      let observed := words.getD i 0
      if observed ≠ canary then mismatch "canary" name i observed canary
  for i in List.range 4 do
    let expected := frameGuards.getD i 0
    let observed := guards.getD i 0
    if observed ≠ expected then mismatch "frame" name i observed expected

def xorAt (idx v : Nat) (xs : List Nat) : List Nat :=
  List.mapIdx (fun i x => if i = idx then x ^^^ v else x) xs

def runMain : IO Unit := do
  let cw ← IO.getEnv "DIFF_CONTROL_WORD"
  let cf ← IO.getEnv "DIFF_CONTROL_FRAME"
  let controlWord := Option.filter (fun s => s ≠ "") cw
  let controlFrame := Option.filter (fun s => s ≠ "") cf
  let tableText ← IO.FS.readFile "differential/cases.tsv"
  let leanText ← IO.FS.readFile "differential/out/lean.obs"
  let zigText ← IO.FS.readFile "differential/out/zig.obs"
  match parseTable tableText with
  | none => fail "error: cannot parse differential/cases.tsv"
  | some cases =>
      match controlWord with
      | some target =>
          if (cases.foldl (fun found c => found || (c.name == target)) false) = false then
            fail s!"error: control case {target} not in cases.tsv"
      | none => pure ()
      match controlFrame with
      | some target =>
          if (cases.foldl (fun found c => found || (c.name == target)) false) = false then
            fail s!"error: control case {target} not in cases.tsv"
      | none => pure ()
      let leanLines := (leanText.splitOn "\n").filter (fun l => l ≠ "")
      let zigLines := (zigText.splitOn "\n").filter (fun l => l ≠ "")
      if leanLines.length ≠ cases.length then
        fail s!"error: lean.obs has {leanLines.length} lines, table has {cases.length}"
      if zigLines.length ≠ cases.length then
        fail s!"error: zig.obs has {zigLines.length} lines, table has {cases.length}"
      let mut defined := 0
      let mut excluded := 0
      for (c, idx) in cases.zipIdx do
        let leanRaw := leanLines.getD idx ""
        let zigRaw := zigLines.getD idx ""
        match parseLine leanRaw, parseLine zigRaw with
        | some leanLine, some zigLine => do
            let reason := domainReason c.tag c.start c.stop c.count0 c.capacity
            if reason = "-" then
              defined := defined + 1
              match leanLine, zigLine with
              | .defined leanName leanOutcome leanCount leanWords leanGuards,
                .defined zigName zigOutcome zigCount zigWords zigGuards => do
                  if leanName ≠ c.name then
                    fail s!"error: lean.obs case {leanName} at line {idx + 1}, table says {c.name}"
                  if zigName ≠ c.name then
                    fail s!"error: zig.obs case {zigName} at line {idx + 1}, table says {c.name}"
                  checkDefined controlWord c leanName leanOutcome leanCount leanWords leanGuards
                  let zigGuards :=
                    match controlFrame with
                    | some target => if target = c.name then xorAt 2 0x100 zigGuards else zigGuards
                    | none => zigGuards
                  checkDefined controlWord c zigName zigOutcome zigCount zigWords zigGuards
                  checkLineEq c.name leanRaw zigRaw
              | _, _ => fail s!"error: case {c.name}: runners disagree on line shape"
            else
              excluded := excluded + 1
              match leanLine, zigLine with
              | .excluded leanName leanReason, .excluded zigName zigReason => do
                  if leanName ≠ c.name ∨ zigName ≠ c.name then
                    fail s!"error: excluded case names differ at line {idx + 1}"
                  if leanReason ≠ reason then
                    fail s!"mismatch kind=excluded case={c.name} index=0 observed={leanReason} expected={reason}"
                  if zigReason ≠ reason then
                    fail s!"mismatch kind=excluded case={c.name} index=0 observed={zigReason} expected={reason}"
                  checkLineEq c.name leanRaw zigRaw
              | _, _ => fail s!"error: case {c.name}: runners disagree on line shape"
            IO.println s!"ok {c.name}"
        | _, _ => fail s!"error: cannot parse observation line for case {c.name}"
      IO.println s!"OK {defined} defined cases, {excluded} excluded cases matched"

end DifferentialCompare

/-- Entry point for `lake env lean --run`. -/
def main : IO Unit := DifferentialCompare.runMain
