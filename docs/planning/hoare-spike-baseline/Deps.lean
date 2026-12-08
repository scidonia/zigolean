/-
# Dependency manifest for the Hoare/spatial spike baseline (a66f156)

Run inside a built project environment:

    lake env lean docs/planning/hoare-spike-baseline/Deps.lean > deps.json

The script walks the transitive constant dependencies of the pinned targets,
restricting the walk to declarations owned by this repository's Lean library
(module names `Zigolean` or `Zigolean.*`).  It prints one JSON document:

* `targets` — each target's module, closure size, and declaration list;
* `union`  — the deduplicated manifest over all targets, one entry per
  project-owned declaration;
* `shared` — declarations reached from at least two targets, counted once in
  `union`.

Foundational constants from Lean, LeanLLVM and mathlib are outside the walk;
they are the fixed foundations the experiment compares against.
-/
import Lean
import Zigolean.Writer.PushRecProof
import Zigolean.ParserProof.Compiled.Entries
import Zigolean.ParserProof.Compiled.Production

open Lean

namespace HoareBaseline

/-- The pinned targets.  `pushRec_correct_core` and `pushRec_total_correct` are
the public writer corollaries; `emitted_producer_consumer` is the integration
result the assessment asks to trace. -/
def targets : List Name :=
  [ `Zigolean.Writer.pushRec_correct
  , `Zigolean.Writer.pushRec_correct_core
  , `Zigolean.Writer.pushRec_total_correct
  , `Zigolean.ParserProof.Compiled.writeEntries_spec
  , `Zigolean.ParserProof.Compiled.writeSentinels_spec
  , `Zigolean.ParserProof.Compiled.emitted_producer_consumer
  ]

/-- The module that declares `n`, if the environment records one. -/
def moduleName? (env : Environment) (n : Name) : Option Name :=
  match env.getModuleIdxFor? n with
  | some idx =>
    let mods := env.header.moduleNames
    if h : idx.toNat < mods.size then some mods[idx.toNat] else none
  | none => none

/-- The declaring module's name as text, or `<none>`. -/
def moduleString (env : Environment) (n : Name) : String :=
  ((moduleName? env n).map Name.toString).getD "<none>"

/-- A declaration is project-owned when its module belongs to this library. -/
def isProject (env : Environment) (n : Name) : Bool :=
  match moduleName? env n with
  | some m =>
    let s := m.toString
    s == "Zigolean" || s.startsWith "Zigolean."
  | none => false

/-- Transitive project-owned dependency closure.  Non-project constants are
not entered, so the walk stops at the fixed foundations. -/
partial def closure (env : Environment) (seen : NameSet) : List Name → NameSet
  | [] => seen
  | n :: rest =>
    if seen.contains n then closure env seen rest
    else if !isProject env n then closure env seen rest
    else
      let seen := seen.insert n
      let deps := ((env.find? n).map (·.getUsedConstantsAsSet.toList)).getD []
      closure env seen (deps ++ rest)

def kindName : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "recursor"

def declJson (env : Environment) (n : Name) : Json :=
  let kind := match env.find? n with
    | some ci => kindName ci
    | none => "missing"
  Json.mkObj
    [ ("name", toJson n.toString)
    , ("module", toJson (moduleString env n))
    , ("kind", toJson kind)
    ]

def declarationsJson (env : Environment) (s : NameSet) : Json :=
  toJson (s.toList.map (declJson env))

end HoareBaseline

open Lean Elab Command in
elab "#hoare_manifest" : command => do
  let env ← getEnv
  for t in HoareBaseline.targets do
    if (env.find? t).isNone then
      throwError "pinned target is missing: {t}"
  let perTarget : List (Name × NameSet) :=
    HoareBaseline.targets.map fun t => (t, HoareBaseline.closure env {} [t])
  let unionSet : NameSet :=
    perTarget.foldl (fun acc (_, s) => acc.union s) {}
  let sumSizes : Nat :=
    (perTarget.map fun (_, s) => s.size).sum
  let shared := unionSet.toList.filter fun n =>
    (perTarget.filter fun (_, s) => s.contains n).length ≥ 2
  let targetsJson : Json :=
    toJson (perTarget.map fun (t, s) =>
      Json.mkObj
        [ ("name", toJson t.toString)
        , ("module", toJson (HoareBaseline.moduleString env t))
        , ("closure_size", toJson s.size)
        , ("declarations", HoareBaseline.declarationsJson env s)
        ])
  let sharedJson : Json :=
    toJson (shared.map fun n =>
      Json.mkObj
        [ ("name", toJson n.toString)
        , ("targets", toJson ((perTarget.filter fun (_, s) => s.contains n).map fun (t, _) => t.toString))
        ])
  let json : Json :=
    Json.mkObj
      [ ("targets", targetsJson)
      , ("sum_target_closure_sizes", toJson sumSizes)
      , ("union", Json.mkObj
          [ ("size", toJson unionSet.size)
          , ("declarations", HoareBaseline.declarationsJson env unionSet)
          ])
      , ("shared", Json.mkObj
          [ ("count", toJson shared.length)
          , ("declarations", sharedJson)
          ])
      ]
  logInfo m!"{json.compress}"

#hoare_manifest
