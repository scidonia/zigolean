# Repository instructions

Pins: Lean `4.35.0` (`lean-toolchain`), Zig `0.17.1` (the version of the locked
nixpkgs; exposed as `.#pins.zigVersion`), Lean-LLVM `dcfcb07`
(`lakefile.toml`, `lake-manifest.json`, and the `leanllvm` flake input), and
mathlib `56a0058` (resolved by the manifest, never nix-built).

## Build

- Local: `nix develop -c lake build`.
- Offline (no network route; every input and package resolves from the store):
  `nix develop --offline -c lake build`.
- Remote: the procedure in `README.md`. The host builds from the archived flake
  closure; it never resolves a dependency itself.
- `lake update` is never run: `lake-manifest.json` is committed, and the `lake`
  wrapper installed by the dev shell refuses `update` and `upgrade`. The
  manifest is regenerated only by `tools/gen-lake-manifest.sh` from the pinned
  LeanLLVM source when a pin changes.

## Allowed axioms

Every theorem in this repository may depend only on `propext`,
`Classical.choice`, and `Quot.sound`. `sorryAx` is not allowed. Any further
axiom must be recorded here before it is used, and every theorem gets
`#print axioms` evidence.

## Tests

- The repository has no Lean test framework. Repository-wide checks are tracked
  bash scenarios under `tools/checks/` and `tests/checks/`, run with plain
  `bash`; module-local checks live beside the module that owns them, usually in
  its `checks/` or `contracts/` directory but also as a top-level script in the
  module's own directory (for example `verify.sh`). A scenario may invoke
  `nix develop --offline`.
- Scenario files are contracts: an implementer does not edit one to make it
  pass.
- The pinned checks are re-run after each later work item: `bash
  tools/checks/z1-devshell.sh` and `bash tests/checks/z7-compare.sh`.

## Environment limits

- The remote build host has no GitHub route; only `cache.nixos.org` is
  reachable.
- mathlib is not on `cache.nixos.org`.
- A build therefore has the archived flake lock graph plus `cache.nixos.org`
  substitution available, and nothing else.
