/-
Kernel-side reference for the four recorded list fixtures.

The fixture modules keep their payload definitions private, so this table
restates the inputs and the post payload lists those fixtures record: empty,
singleton, repeated payloads and noncontiguous nodes. The guard requires every
post to be `List.reverse` of its input at elaboration time. The program prints
one `input` and one `reverse` line per fixture, in the same form the native
harness prints.

The empty row is extra defined behavior of the emitted body and the harness, not
an instance of the reversal contract: `ReversalPre` requires a nonempty node
list, so `reversalContract` promises nothing at the empty shape. The other three
rows are contract instances.
-/

namespace P9Reference

/-- Render a payload list as `[v1, v2, ...]`, or `[]` when empty. -/
def renderPayloads (xs : List UInt32) : String :=
  "[" ++ String.intercalate ", " (xs.map (fun x => toString x.toNat)) ++ "]"

/-- One row per recorded fixture: name, input payloads, post payloads. -/
def rows : List (String × List UInt32 × List UInt32) :=
  [("empty", [], []),
   ("singleton", [42], [42]),
   ("repeated", [7, 7], [7, 7]),
   ("noncontiguous", [7, 9], [9, 7])]

-- Every recorded post is the reverse of its input.
#guard rows.all (fun (_, input, post) => post = input.reverse)

end P9Reference

def main : IO Unit := do
  for (name, input, post) in P9Reference.rows do
    IO.println s!"{name} input {P9Reference.renderPayloads input}"
    IO.println s!"{name} reverse {P9Reference.renderPayloads post}"
