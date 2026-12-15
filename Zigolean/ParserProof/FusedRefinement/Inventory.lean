/-
# Fused source inventory

Immutable anchors for the shipped fused parser, sink, DOM builder, tiny
builder, and loader boundary.  The hashes identify the inspected snapshot; the
library does not contain a Z0 translation of these files.
-/
set_option autoImplicit false

namespace Zigolean.ParserProof.FusedRefinement

structure SourceFile where
  path : String
  blob : String
  sha256 : String
  lines : Nat
deriving Repr, DecidableEq

structure SourceAnchor where
  file : String
  startLine : Nat
  endLine : Nat
  symbol : String
deriving Repr, DecidableEq

def fusedExtFile : SourceFile :=
  { path := "python/src/zigolean_fused_ext.zig",
    blob := "d6477fc4cb9b12cc074a230d6036dda7a8800fcd",
    sha256 := "ff1be71d42af04018fdac3669c117f67583fee0ebbbb60d93472477c5f719ac1",
    lines := 1197 }

def sinkFile : SourceFile :=
  { path := "python/src/zigolean_sink.zig",
    blob := "537ddec4fab1756635230bfcb9ab81e7fcd3f8bf",
    sha256 := "496b6605ad65decbc40d9fb35c7414502ee6f94ecbf62124d155f2d562ac2e2a",
    lines := 945 }

def domFile : SourceFile :=
  { path := "python/src/zigolean_dom.zig",
    blob := "729b02f6216d28878e66a1fa1bd864091a0442a0",
    sha256 := "465b4a97e16828ffa53bd9b8695ebe493914060ff46a6466a633c941989ea345",
    lines := 1772 }

def tinyExtFile : SourceFile :=
  { path := "python/src/zigolean_tiny_ext.zig",
    blob := "cded0473225da1de9ccbed4e402813e773a7becf",
    sha256 := "a53ab79d01f5e1f3757e84e2dbed0ebe26192b285ffd8a2aca9f34a88d8ad118",
    lines := 375 }

def jsonExtFile : SourceFile :=
  { path := "python/src/zigolean_json_ext.zig",
    blob := "cf2e73e990871882355aeb9ecb431e0e0cb1fb71",
    sha256 := "3cc9f43031ace542b695741e4dcefc478f92598bfaccaf9557f9c4708eae0843",
    lines := 4027 }

def sourceFiles : List SourceFile :=
  [fusedExtFile, sinkFile, domFile, tinyExtFile, jsonExtFile]

def sourceFile? (path : String) : Option SourceFile :=
  sourceFiles.find? (fun f => f.path = path)

def shortUtf8Anchor : SourceAnchor :=
  { file := "python/src/zigolean_fused_ext.zig",
    startLine := 1011, endLine := 1061, symbol := "shortUtf8" }

def validUtf8Anchor : SourceAnchor :=
  { file := "python/src/zigolean_fused_ext.zig",
    startLine := 1063, endLine := 1089, symbol := "validUtf8" }

def materializeInnerAnchor : SourceAnchor :=
  { file := "python/src/zigolean_fused_ext.zig",
    startLine := 1090, endLine := 1174, symbol := "materializeInner" }

def materializeAnchor : SourceAnchor :=
  { file := "python/src/zigolean_fused_ext.zig",
    startLine := 1176, endLine := 1187, symbol := "materialize" }

def tinyMaterializeAnchor : SourceAnchor :=
  { file := "python/src/zigolean_tiny_ext.zig",
    startLine := 358, endLine := 371, symbol := "materializeTiny" }

def fusedLoadsAnchor : SourceAnchor :=
  { file := "python/src/zigolean_json_ext.zig",
    startLine := 1003, endLine := 1012, symbol := "fusedLoads" }

def docViewAnchor : SourceAnchor :=
  { file := "python/src/zigolean_json_ext.zig",
    startLine := 945, endLine := 995, symbol := "docView" }

def bitwiseAndAnchor : SourceAnchor :=
  { file := "python/src/zigolean_fused_ext.zig",
    startLine := 103, endLine := 1050, symbol := "bitwise-and" }

def simdAnchor : SourceAnchor :=
  { file := "python/src/zigolean_fused_ext.zig",
    startLine := 108, endLine := 113, symbol := "specialMask" }

def floatAnchor : SourceAnchor :=
  { file := "python/src/zigolean_fused_ext.zig",
    startLine := 946, endLine := 955, symbol := "parseNumber-float" }

def stdAnchor : SourceAnchor :=
  { file := "python/src/zigolean_fused_ext.zig",
    startLine := 865, endLine := 871, symbol := "parseNumber-std-math" }

def importAnchor : SourceAnchor :=
  { file := "python/src/zigolean_fused_ext.zig",
    startLine := 48, endLine := 50, symbol := "imports" }

def intFromPtrAnchor : SourceAnchor :=
  { file := "python/src/zigolean_sink.zig",
    startLine := 786, endLine := 801, symbol := "intFromPtr-staging" }

def atomicAnchor : SourceAnchor :=
  { file := "python/src/zigolean_sink.zig",
    startLine := 177, endLine := 182, symbol := "ensureEntryTable" }

def comptimeAnchor : SourceAnchor :=
  { file := "python/src/zigolean_sink.zig",
    startLine := 263, endLine := 266, symbol := "Ctx" }

def anytypeAnchor : SourceAnchor :=
  { file := "python/src/zigolean_sink.zig",
    startLine := 297, endLine := 300, symbol := "sinkFail" }

def externAnchor : SourceAnchor :=
  { file := "python/src/zigolean_fused_ext.zig",
    startLine := 56, endLine := 64, symbol := "externs" }

def aggregateAnchor : SourceAnchor :=
  { file := "python/src/zigolean_dom.zig",
    startLine := 40, endLine := 56, symbol := "PyUnicode-layouts" }

def SourceManifest : Prop :=
  fusedExtFile.path = "python/src/zigolean_fused_ext.zig" ∧
  fusedExtFile.blob = "d6477fc4cb9b12cc074a230d6036dda7a8800fcd" ∧
  fusedExtFile.sha256 =
    "ff1be71d42af04018fdac3669c117f67583fee0ebbbb60d93472477c5f719ac1" ∧
  fusedExtFile.lines = 1197 ∧
  sinkFile.path = "python/src/zigolean_sink.zig" ∧
  sinkFile.blob = "537ddec4fab1756635230bfcb9ab81e7fcd3f8bf" ∧
  sinkFile.sha256 =
    "496b6605ad65decbc40d9fb35c7414502ee6f94ecbf62124d155f2d562ac2e2a" ∧
  sinkFile.lines = 945 ∧
  domFile.path = "python/src/zigolean_dom.zig" ∧
  domFile.blob = "729b02f6216d28878e66a1fa1bd864091a0442a0" ∧
  domFile.sha256 =
    "465b4a97e16828ffa53bd9b8695ebe493914060ff46a6466a633c941989ea345" ∧
  domFile.lines = 1772 ∧
  tinyExtFile.path = "python/src/zigolean_tiny_ext.zig" ∧
  tinyExtFile.blob = "cded0473225da1de9ccbed4e402813e773a7becf" ∧
  tinyExtFile.sha256 =
    "a53ab79d01f5e1f3757e84e2dbed0ebe26192b285ffd8a2aca9f34a88d8ad118" ∧
  tinyExtFile.lines = 375 ∧
  jsonExtFile.path = "python/src/zigolean_json_ext.zig" ∧
  jsonExtFile.blob = "cf2e73e990871882355aeb9ecb431e0e0cb1fb71" ∧
  jsonExtFile.sha256 =
    "3cc9f43031ace542b695741e4dcefc478f92598bfaccaf9557f9c4708eae0843" ∧
  jsonExtFile.lines = 4027 ∧
  shortUtf8Anchor = ⟨"python/src/zigolean_fused_ext.zig", 1011, 1061, "shortUtf8"⟩

theorem sourceManifest_holds : SourceManifest := by
  unfold SourceManifest
  decide +kernel

def AnchorInFile (a : SourceAnchor) (f : SourceFile) : Prop :=
  a.file = f.path ∧ a.startLine ≤ a.endLine ∧ a.endLine ≤ f.lines

theorem w_source_manifest : SourceManifest := sourceManifest_holds

theorem w_shortUtf8_anchor :
    shortUtf8Anchor.startLine = 1011 ∧ shortUtf8Anchor.endLine = 1061 ∧
      shortUtf8Anchor.endLine ≤ fusedExtFile.lines := by
  decide +kernel

theorem w_anchor_bounds_shortUtf8 : AnchorInFile shortUtf8Anchor fusedExtFile := by
  unfold AnchorInFile
  decide +kernel

theorem w_anchor_bounds_validUtf8 : AnchorInFile validUtf8Anchor fusedExtFile := by
  unfold AnchorInFile
  decide +kernel

theorem w_anchor_bounds_materializeInner : AnchorInFile materializeInnerAnchor fusedExtFile := by
  unfold AnchorInFile
  decide +kernel

theorem w_anchor_bounds_materialize : AnchorInFile materializeAnchor fusedExtFile := by
  unfold AnchorInFile
  decide +kernel

theorem w_anchor_bounds_tinyMaterialize : AnchorInFile tinyMaterializeAnchor tinyExtFile := by
  unfold AnchorInFile
  decide +kernel

theorem w_anchor_bounds_fusedLoads : AnchorInFile fusedLoadsAnchor jsonExtFile := by
  unfold AnchorInFile
  decide +kernel

theorem w_anchor_bounds_docView : AnchorInFile docViewAnchor jsonExtFile := by
  unfold AnchorInFile
  decide +kernel

theorem w_anchor_bounds_bitwiseAnd : AnchorInFile bitwiseAndAnchor fusedExtFile := by
  unfold AnchorInFile
  decide +kernel

theorem w_anchor_bounds_simd : AnchorInFile simdAnchor fusedExtFile := by
  unfold AnchorInFile
  decide +kernel

theorem w_anchor_bounds_float : AnchorInFile floatAnchor fusedExtFile := by
  unfold AnchorInFile
  decide +kernel

theorem w_anchor_bounds_std : AnchorInFile stdAnchor fusedExtFile := by
  unfold AnchorInFile
  decide +kernel

theorem w_anchor_bounds_import : AnchorInFile importAnchor fusedExtFile := by
  unfold AnchorInFile
  decide +kernel

theorem w_anchor_bounds_intFromPtr : AnchorInFile intFromPtrAnchor sinkFile := by
  unfold AnchorInFile
  decide +kernel

theorem w_anchor_bounds_atomic : AnchorInFile atomicAnchor sinkFile := by
  unfold AnchorInFile
  decide +kernel

theorem w_anchor_bounds_comptime : AnchorInFile comptimeAnchor sinkFile := by
  unfold AnchorInFile
  decide +kernel

theorem w_anchor_bounds_anytype : AnchorInFile anytypeAnchor sinkFile := by
  unfold AnchorInFile
  decide +kernel

theorem w_anchor_bounds_extern : AnchorInFile externAnchor fusedExtFile := by
  unfold AnchorInFile
  decide +kernel

theorem w_anchor_bounds_aggregate : AnchorInFile aggregateAnchor domFile := by
  unfold AnchorInFile
  decide +kernel

end Zigolean.ParserProof.FusedRefinement
