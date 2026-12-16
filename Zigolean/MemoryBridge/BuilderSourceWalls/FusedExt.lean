/-
Fused-extension source walls from `python/src/zigolean_fused_ext.zig`.
-/
import Zigolean.MemoryBridge.BuilderSourceWalls.Types

set_option autoImplicit false

namespace Zigolean.MemoryBridge

def builderInputWallsFusedExt : List BuilderSourceWall :=
  [ ⟨"zigolean_tiny_materialize", "python/src/zigolean_fused_ext.zig",
      "extern fn zigolean_tiny_materialize(doc: [*]const u8, n: u64) ?*PyObject;", 64, 64,
      "externBoundary/ABI",
      "zigolean_tiny_materialize: tiny-builder extern boundary called from materializeInner; no exact row for this extern declaration/call contract in the existing parser wall manifest"⟩ ]

def builderInputWallZ0FeaturesFusedExt : List (String × List String) :=
  [ ⟨"zigolean_tiny_materialize",
      ["extern-fn-decl", "extern-call", "abi-boundary"]⟩ ]

end Zigolean.MemoryBridge
