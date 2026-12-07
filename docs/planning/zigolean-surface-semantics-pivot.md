# North Star pivot: Zig surface semantics with a denotation

Recorded 3 December 2026. Supersedes the certified-compilation goal as the active
North Star; it does not delete that work.

## Decision

- **Active North Star**: a Lean model of the *real Zig surface syntax* with a
  denotation, covering exactly the fragment the JSON kernel
  (`lean-llvm/kernel/json/zig/`) uses.
- **Paused**: certified compilation (single Zig source compiled to a typed core,
  lowered to Lean-LLVM, with certification theorems). Its items and evidence on
  `dag/pointer-refinement` remain valid for the configurations they measured and
  are not reopened; no new certified-compilation item is started.
- **Coverage**: exactly the surface constructs the JSON kernel uses, extracted
  mechanically by `json-surface/scan.sh` and listed in
  `json-surface/spec/zig-surface-json.md`. The whole admitted surface is not the first
  target.
- **Denotation form**: a model theorem. The surface denotation is defined by
  elaboration to the typed core, and its soundness is proved against the core
  `Step` relation. It is not introduced as a primitive axiom.

## Why this order

The JSON port needs a meaning for the Zig it already contains before any
certification claim is useful: the certified-compilation pipeline proved things
about an admitted core, while the kernel is written in real Zig that the core did
not model. Establishing the surface meaning first gives the later compilation
claim a subject.

## Performance goal

Continue until native JSON walking is within 10% of the C walk: the matched
ReleaseFast aggregate is already 0.964474, but `nested-1m` regresses 3.105x and
ReleaseSafe is 1.068547. Those are tracked in Lean-LLVM's roadmap, not here.

## Consequence for the existing roadmap

`ROADMAP.md` keeps its completed Z items and adds phase L for the surface
semantics. `ROADMAP-POINTER.md` items stay as delivered evidence; the file gains
a pause note. No item is deleted and no axiom set changes.
