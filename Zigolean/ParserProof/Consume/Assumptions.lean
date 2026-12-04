import Zigolean.ParserProof.Consume.InventoryCheck
import Zigolean.Externs.Basic

/-!
The trust labels, the pin constants, the C calling convention, and the table
coverage of the five linked externs.

## Limits

Two facts this item does not establish, recorded so they are not read as proved:

* The transcription in `Zigolean.ParserProof.Core.Inventory` is the pinned
  stock-Zig source's. No Lean term denotes that source and the library has no
  `sha256`, so a proposition naming the correspondence would be either vacuous or
  a new axiom; the sha256 constants in `ExternPins` are the evidence a reader
  checks against `source-verification/SHA256SUMS`.
* "Every extern call" in this item means every recorded call site: the nine
  table rows whose callee is a linked extern, six in `walkBody` and three in
  `scalarAt`, and the assemblies take one site per instance. A site carries the
  recorded `CallSite` row it is, but its `arg` and `mem` are not tied to the
  pinned C call's argument values or memory: that identity is an interface
  assumption — the caller's site is the call — not a proved correspondence, and
  no theorem depends on a proposition standing for it.

Neither limit is assumed by a theorem: no conclusion depends on a proposition
standing for either.
-/

namespace Zigolean.ParserProof.Consume

open Zigolean.Externs
open Zigolean.ParserProof.Core

/-- The trust labels: every linked extern body is trusted, not proved; its native
check covers defined cases. -/
structure TrustedExterns : Prop where
  stringBody : stringBodyDecl.bodyStatus = .trusted
  gapRecover : gapRecoverDecl.bodyStatus = .trusted
  bodyScan : bodyScanDecl.bodyStatus = .trusted
  sourceOffset : sourceOffsetDecl.bodyStatus = .trusted
  validateBody : validateBodyDecl.bodyStatus = .trusted

theorem trustedExterns : TrustedExterns := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The pins: the walk, the helper translation unit, and the writer body. -/
structure ExternPins : Prop where
  walkCommit : Zigolean.Externs.pinCommit = "89250da2e85080b0c4aaa4a8da87fc96863eea6c"
  walkSha : Zigolean.Externs.pinWalkSha256 =
    "586c1711907b14525dffd7f5f7637f7f7df5a67ad7446ecab9907ea0a9416845"
  helpersSha : Zigolean.Externs.pinHelpersSha256 =
    "8a347464952e60002fe9f646b64ae7a498a2bf266175b5b8880db1f8bcbe2394"
  pushRecSha : pinPushRecSha256 =
    "314555796ce2a3d5cc076d91bd88e3c12be93687cbf16be6be52e8255b079055"

theorem externPins : ExternPins := ⟨rfl, rfl, rfl, rfl⟩

/-- Every linked extern crosses the boundary with the C convention, one scalar or
scalar pointer per parameter, and the arity of its argument record. -/
structure CForeignABI : Prop where
  stringBodyConv : stringBodyDecl.sig.conv = .c
  stringBodyArity : stringBodyDecl.sig.params.length = 10
  gapRecoverConv : gapRecoverDecl.sig.conv = .c
  gapRecoverArity : gapRecoverDecl.sig.params.length = 8
  bodyScanConv : bodyScanDecl.sig.conv = .c
  bodyScanArity : bodyScanDecl.sig.params.length = 4
  sourceOffsetConv : sourceOffsetDecl.sig.conv = .c
  sourceOffsetArity : sourceOffsetDecl.sig.params.length = 4
  validateBodyConv : validateBodyDecl.sig.conv = .c
  validateBodyArity : validateBodyDecl.sig.params.length = 8

theorem cForeignABI : CForeignABI :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every declared extern has a recorded call site: the table coverage this item
proves. It says nothing about the pinned source; see the limits note above. -/
def CallSiteCoverage : Prop :=
  ∀ d ∈ externs, ∃ c, c ∈ callSites ∧ c.callee = d.name

theorem callSiteCoverage : CallSiteCoverage := by
  intro d hd
  simp only [externs, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨347, "walkBody", "llzig_string_body"⟩, by decide, rfl⟩
  · exact ⟨⟨707, "scalarAt", "llzig_gap_recover"⟩, by decide, rfl⟩
  · exact ⟨⟨319, "walkBody", "llzig_body_scan"⟩, by decide, rfl⟩
  · exact ⟨⟨373, "walkBody", "llzig_source_offset"⟩, by decide, rfl⟩
  · exact ⟨⟨308, "walkBody", "llzig_validate_body"⟩, by decide, rfl⟩

#print axioms trustedExterns
#print axioms externPins
#print axioms cForeignABI
#print axioms callSiteCoverage

end Zigolean.ParserProof.Consume
