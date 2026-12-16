/-
Builder DOM constructor source walls from `python/src/zigolean_dom.zig`.
-/
import Zigolean.MemoryBridge.BuilderSourceWalls.Types

set_option autoImplicit false

namespace Zigolean.MemoryBridge

def builderInputWallsDomConstructors : List BuilderSourceWall :=
  [ ⟨"newBigInt", "python/src/zigolean_dom.zig",
      "pub fn newBigInt(doc: [*]const u8, start: u64, len: usize, scratch: *Scratch) Fail!*PyObject {", 1000, 1003,
      "externCall/tryStmt/cStringTransition/pointerString",
      "newBigInt: `try cString` failure propagation, cString scratch ensure/copy/NUL-terminator transition, plus PyLong_FromString extern call and a pointer-to-string content relation; the partial scratch bounds and CPython post do not tie doc/start/len to the returned pointer or model the cString failure branch"⟩
  , ⟨"newFloatLexeme", "python/src/zigolean_dom.zig",
      "pub fn newFloatLexeme(doc: [*]const u8, start: u64, len: usize, scratch: *Scratch) Fail!*PyObject {", 1007, 1012,
      "externCall/tryStmt/cStringTransition/pointerString/floatResultTest",
      "newFloatLexeme: `try cString` failure propagation, cString transition/failure, PyOS_string_to_double pointer content, PyErr_Occurred result test and the newFloat bit conversion are not tied to the pinned doc/start/len inputs; the row remains a wall"⟩
  , ⟨"newAsciiString", "python/src/zigolean_dom.zig",
      "pub inline fn newAsciiString(p: [*]const u8, len: usize) Fail!*PyObject {", 1016, 1031,
      "externCall/unicodeWriteLoop/unicodeStorageLayout/pointerCast/memcpy",
      "newAsciiString: PyUnicode_New extern call, base+@sizeOf(PyASCIIObject) pointer layout, short/long write loops and @memcpy; the UnicodeStorage write bounds assume an external UnicodeStorageAt and do not derive storage from the allocation or tie written code points to p"⟩
  , ⟨"newUtf8String", "python/src/zigolean_dom.zig",
      "pub fn newUtf8String(p: [*]const u8, len: usize) Fail!*PyObject {", 1033, 1035,
      "externCall/pointerSlice/stringContentRelation",
      "newUtf8String: PyUnicode_FromStringAndSize extern call; its post bounds the code-point count and scalar discipline but does not relate the resulting string's code points to the bytes at p within len, so no exact content denotation is closed"⟩
  , ⟨"newUnicodeKnown", "python/src/zigolean_dom.zig",
      "pub fn newUnicodeKnown(p: [*]const u8, byte_len: usize, nchars: usize, maxchar: u32) Fail!*PyObject {", 1065, 1101,
      "externCall/unicodeWriteLoop/unicodeStorageLayout/alignCast",
      "newUnicodeKnown: PyUnicode_New extern call, pointer/alignment casts, compact write loops at 1/2/4-byte units and code-point count bound (the source loop increments o without proving o < nchars); no allocation-to-UnicodeStorageAt correspondence or content denotation"⟩
  , ⟨"newUnicodeFromCodes", "python/src/zigolean_dom.zig",
      "pub inline fn newUnicodeFromCodes(codes: [*]const u32, nchars: usize, maxchar: u32) Fail!*PyObject {", 1114, 1145,
      "externCall/unicodeWriteLoop/unicodeStorageLayout/alignCast/memcpy",
      "newUnicodeFromCodes: PyUnicode_New extern call, code-array pointer reads, width-dependent masking, pointer/alignment casts and @memcpy; no exact content denotation from codes/nchars/maxchar or allocation-to-storage correspondence"⟩ ]

def builderInputWallZ0FeaturesDomConstructors : List (String × List String) :=
  [ ⟨"newBigInt",
      ["extern-call", "try-stmt", "cString-transition", "scratch-slice",
       "pointer-to-string"]⟩
  , ⟨"newFloatLexeme",
      ["extern-call", "try-stmt", "cString-transition", "scratch-slice",
       "pointer-to-string", "float-result-test"]⟩
  , ⟨"newAsciiString",
      ["extern-call", "orelse-early-return", "unicode-write-loop",
       "unicode-storage-layout", "ptr-cast", "size-of", "memcpy"]⟩
  , ⟨"newUtf8String",
      ["extern-call", "pointer-slice", "string-content-relation"]⟩
  , ⟨"newUnicodeKnown",
      ["extern-call", "orelse-early-return", "unicode-write-loop",
       "unicode-storage-layout", "ptr-cast", "align-cast", "size-of"]⟩
  , ⟨"newUnicodeFromCodes",
      ["extern-call", "orelse-early-return", "unicode-write-loop",
       "unicode-storage-layout", "ptr-cast", "align-cast", "size-of",
       "memcpy"]⟩ ]

end Zigolean.MemoryBridge
