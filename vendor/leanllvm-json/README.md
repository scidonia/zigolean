# Vendored LeanLLVM JSON audit copy

This directory is an **audit copy, not a build input**. It records the
`LeanLLVM.JSON` closure of the eight starting modules below and keeps all 276
closure modules byte-for-byte from the sibling working tree at their
sibling-relative paths. `MANIFEST.tsv` maps every copy to the pin: each row
records the sibling path, the sha256 of the sibling worktree file, the sha256 of
the same path at the pin, the relation between them, a provider, and that the
copy is present and consumes the pin. No library claims a module here, no build
target roots one, and `lakefile.toml` declares no `LeanLLVMJson` library. A second
library claiming even one module the pin provides would make that module's name
undecidable for any importer: `lake` then refuses to resolve it with `could not
disambiguate the module ... multiple packages provide distinct definitions`, so
this copy claims none.

## Premise correction

T15's original premise was that the pinned LeanLLVM package is a sanitized subset
that lacks `ParseNative` and the refinement modules, so the sibling's full model
had to be vendored here and compiled. That premise is false: the package pinned
at `dcfcb07491d200cde9179b59e044a0f49a3db722` supplies the full `LeanLLVM.JSON`
model, including `ParseNative` and the refinement modules. The one
`sibling-differs` row records a removal the sibling made relative to the pin, not
a module the pin lacks. This record therefore supersedes the roadmap's
build-target evidence: no module in this directory is claimed, rooted, or
compiled, and consumers import the pin's modules.

## Provenance

- Sibling LeanLLVM working tree: commit `1e416300d10920864f3fdaac707366ae7d413187`,
  with the uncommitted `LeanLLVM/JSON` files listed here.
- Pinned core: `dcfcb07491d200cde9179b59e044a0f49a3db722`, the revision that
  `lakefile.toml` and `lake-manifest.json` resolve.
- Closure: 276 `LeanLLVM.JSON` modules, 28 further `LeanLLVM` modules, and 3
  external modules (`ITree.Internal.FloatingPoint`, `Lean`,
  `Mathlib.Data.Nat.Size`). `REVISION.env` records the counts, the hashes of
  every recorded uncommitted `LeanLLVM/JSON` sibling file, and the eight
  starting modules:

      LeanLLVM.JSON.Parse
      LeanLLVM.JSON.ParseNative
      LeanLLVM.JSON.Public
      LeanLLVM.JSON.PublicNative
      LeanLLVM.JSON.Refinement.JsonPipelineSpec
      LeanLLVM.JSON.Refinement.JsonPipelineRefine
      LeanLLVM.JSON.Refinement.JsonEventBridge*
      LeanLLVM.JSON.Refinement.JsonStage2Walk*

Two sibling `LeanLLVM/JSON` files are modified but pin-identical and outside the
closure:

| Sibling path | sha256 |
| --- | --- |
| `LeanLLVM/JSON/StructuralArmB.lean` | `1dcc1fb92638981c9e57d4ed542eabf7e0757179c6aa61ab51b814798c19773c` |
| `LeanLLVM/JSON/StructuralDriver.lean` | `b2f95c3e9e6c90067378aa62da7bd28abc196501c93f509183b1515690197bfe` |

Four sibling `LeanLLVM/JSON` files are untracked and outside the closure:

| Sibling path | sha256 |
| --- | --- |
| `LeanLLVM/JSON/Refinement/JsonTapeSegment.lean` | `85f8d8120660b069d5b6b59976eb281571153f2d964ff180c2660e9706d3a7c0` |
| `LeanLLVM/JSON/Refinement/JsonTapeValidate.lean` | `3ea13710bef9531b961b7bf64250c0465de7325f0892a2f7828cbfd4eb1ef1d7` |
| `LeanLLVM/JSON/Refinement/JsonTapeValueResumeUniversal.lean` | `c46c9f77307c2f104db87b46a7e9fbc8720459ea402bd03eb3cbfd058f231bcf` |
| `LeanLLVM/JSON/StructuralVariants.lean` | `111af50b6f6e923cf0267ac036472414a439f861f2ab496fce6548f031df01fe` |

`JsonTapeSegment`, `JsonTapeValidate` and `StructuralVariants` are byte-identical
to the pinned tree; `JsonTapeValueResumeUniversal` has no pinned counterpart.

## The copy

All 276 closure modules are present at `LeanLLVM/JSON/...` under this directory,
one file per `MANIFEST.tsv` row. Every copy is byte-for-byte the sibling
worktree file; no line is adapted. Each row records `copied=yes` and
`consumed=pin`: the full model comes from the pinned package, and this copy is
not compiled, rooted, or imported by any target.

Exactly one closure module differs from the pinned blob:
`LeanLLVM/JSON/ParseNative.lean` hashes to
`e1a5767500521979a0b1efe8676ecbe015a4e8209778bacab99d00dfa4b0a3ea` and the
pinned blob to `6a1e2e364b2a3681e840b5c05ea3b2d2782152b3765ae74e9e332730e6d6ca98`.
The 195-line sibling version ends at `parseBytesNativeTape`; the 226-line pinned
file additionally declares `nativeTapeRunDelivery` and
`parseBytesNativeTapeDelivery`. The other 275 modules hash identically to the
pin.

## The provider map: 275 pin-identical, one sibling-differs

`MANIFEST.tsv` gives every closure module with its sibling path, the sha256 of
the sibling worktree file, the sha256 of the same path at the pin, the relation
between them, a provider, whether the file is physically vendored, and which
tree it consumes.

| provider | rows | meaning |
| --- | --- | --- |
| `pin-identical` | 275 | the copy equals the pinned blob; `relation=identical`, `consumed=pin` |
| `sibling-differs` | 1 (`LeanLLVM.JSON.ParseNative`) | the copy differs from the pinned blob; `relation=differs`, `consumed=pin` |

No third provider exists, no row is claimed or compiled, and `verify.sh` asserts
that the two provider counts add up to the copied count (276).

### Why `ParseNative` consumes the pin

`LeanLLVM.JSON.ParseNative` is the one module whose sibling bytes differ from
the pin. The difference is a removal, not an addition:

- the pinned blob
  (`6a1e2e364b2a3681e840b5c05ea3b2d2782152b3765ae74e9e332730e6d6ca98`) is the
  superset that retains the delivery entry: its 226-line text carries
  `nativeTapeRunDelivery` and `parseBytesNativeTapeDelivery` on top of the
  195-line sibling text;
- the sibling's dirty worktree file
  (`e1a5767500521979a0b1efe8676ecbe015a4e8209778bacab99d00dfa4b0a3ea`) ends at
  `parseBytesNativeTape`.

The copy preserves the dirty sibling delta's provenance, and the row records
`provider=sibling-differs, consumed=pin` because the pin is the superset. The
delta is therefore **not required** for T5/T11: it removes the delivery entry
rather than supplying a missing one, and the full model is available from the
pinned package. Consumers import the pin's modules, not this directory.

`verify.sh` re-hashes all 276 copies against their rows, requires 275
`pin-identical` and one `sibling-differs` row, requires `consumed=pin` on every
row, requires every `.lean` file under this directory to be a listed row, and
requires `lakefile.toml` to declare no `LeanLLVMJson` target and to keep the
LeanLLVM pin line. Its success line is:

    verify: closure=276 copied=276 claimed=0 pin-identical=275 sibling-differs=1 pin=dcfcb07 ok

## Regeneration

1. Read the sibling checkout at the recorded head and note its uncommitted
   `LeanLLVM/JSON` files.
2. Rebuild the closure from the eight starting modules and write one
   `MANIFEST.tsv` row per module: the module name, its sibling-relative path,
   `sha256sum` of the sibling file, `sha256sum` of the same path at the pin, the
   relation implied by those two values, the provider (`pin-identical` when the
   copy equals the pinned blob, `sibling-differs` otherwise), `copied=yes`, and
   `consumed=pin`.
3. Copy every row's sibling file to the same relative path under this
   directory, re-hash the copy, and confirm it equals the recorded worktree
   hash.
4. Update `REVISION.env` with the sibling head, the pin revision, the closure
   counts, the starting modules, every recorded uncommitted `LeanLLVM/JSON` path
   with its hash, `copied=276`, `claimed=0`, `pin_identical=275`,
   `sibling_differs=1`, `consumed=pin-superset`, `consumed_rows=276`, and the
   explicit `provider_map`.
5. Execute `bash vendor/leanllvm-json/verify.sh` and confirm the success line.

## Limits of the recorded hashes

A sha256 binds a file's bytes at the time it was taken. It does not establish
who wrote them, and it does not show that the sibling or pinned tree still holds
those bytes later. `verify.sh` can re-hash only the files in this directory and
read only `lakefile.toml` and `lake-manifest.json`; it cannot re-derive the
sibling and pinned comparison, so it trusts the table and verifies its internal
consistency: row shape, derived paths, hash syntax, the relation implied by each
pair of hashes, the provider map (275 `pin-identical` rows and one
`sibling-differs` row, adding up to the copied count), every row's
`consumed=pin`, all 276 copies against their rows, the absence of any other
`.lean` file in this directory, the revision record, the two pin lines, and the
absence of a `LeanLLVMJson` build target. The independent cross-checks are
re-hashing the rows against both trees and confirming that the pinned package
provides the modules consumers import.
