/-
Source-level denotations for the shipped CPython layout helpers used by the
adapter (`python/src/zigolean_json_ext.zig:1846-1887`): `unicodeSpan`,
`longTag` and `longDigits`.

Each helper is pinned by its exact source slice and SHA-256 digest. The
denotations are abstract over the CPython 3.12 x86-64 layout record
`Zigolean.CPython.CpythonLayout` and prove only the branch selection and
byte/tag offset denotations the source performs under that record's
assumptions. The raw object field reads, pointer casts and alignment casts
remain outside this module and are recorded as the narrow `aggregateLayout` /
`alignmentCast` walls in `Encoder.RefinementWalls`; the interpreter API calls
(`unicodeSpanUncached`, `detectUnicodeLayout`, `detectLongLayout`) remain the
CPython boundary.
-/
import Zigolean.CPython.Layout

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zigolean.CPython

/-! ## Pinned source text -/

/-- Exact text of `unicodeSpan` (`zigolean_json_ext.zig:1846-1868`),
sha256 `22bcc267166f8e07eab576f04b18df108eb2e20c1c4d22491cd19daa83c3b31d`. -/
def unicodeSpanSourceText : String :=
  "inline fn unicodeSpan(obj: *PyObject) ?[]const u8 {\n" ++
  "    const head: *const PyASCIIObject = @ptrCast(obj);\n" ++
  "    if (unicode_ascii_data_offset != 0 and (head.state & unicode_compact) != 0) {\n" ++
  "        const raw: [*]const u8 = @ptrCast(obj);\n" ++
  "        if ((head.state & unicode_ascii) != 0) {\n" ++
  "            return (raw + unicode_ascii_data_offset)[0..@intCast(head.length)];\n" ++
  "        }\n" ++
  "        if (unicode_units_data_offset >= 2 * @sizeOf(usize)) {\n" ++
  "            const text = @as(\n" ++
  "                *align(1) const ?[*]const u8,\n" ++
  "                @ptrCast(raw + unicode_units_data_offset - @sizeOf(usize)),\n" ++
  "            ).*;\n" ++
  "            if (text) |bytes| {\n" ++
  "                const length = @as(\n" ++
  "                    *align(1) const isize,\n" ++
  "                    @ptrCast(raw + unicode_units_data_offset - 2 * @sizeOf(usize)),\n" ++
  "                ).*;\n" ++
  "                if (length >= 0) return bytes[0..@intCast(length)];\n" ++
  "            }\n" ++
  "        }\n" ++
  "    }\n" ++
  "    return unicodeSpanUncached(obj);\n" ++
  "}\n"

def unicodeSpanSha256 : String :=
  "22bcc267166f8e07eab576f04b18df108eb2e20c1c4d22491cd19daa83c3b31d"

/-- Exact text of `longTag` (`zigolean_json_ext.zig:1879-1882`),
sha256 `5434301435f1a7439796c9a894e28e2d83171325a389902dfc960af8cdac3915`. -/
def longTagSourceText : String :=
  "inline fn longTag(obj: *PyObject) usize {\n" ++
  "    const raw: [*]const u8 = @ptrCast(obj);\n" ++
  "    return @as(*const usize, @ptrCast(@alignCast(raw + @sizeOf(PyObject)))).*;\n" ++
  "}\n"

def longTagSha256 : String :=
  "5434301435f1a7439796c9a894e28e2d83171325a389902dfc960af8cdac3915"

/-- Exact text of `longDigits` (`zigolean_json_ext.zig:1884-1887`),
sha256 `7e2171f8113f1a080410f4afbfa6903b8b37267f559b9f4059f7457e629f7b7b`. -/
def longDigitsSourceText : String :=
  "fn longDigits(obj: *PyObject) [*]const u32 {\n" ++
  "    const raw: [*]const u8 = @ptrCast(obj);\n" ++
  "    return @ptrCast(@alignCast(raw + @sizeOf(PyObject) + @sizeOf(usize)));\n" ++
  "}\n"

def longDigitsSha256 : String :=
  "7e2171f8113f1a080410f4afbfa6903b8b37267f559b9f4059f7457e629f7b7b"

theorem layoutSource_pin_shape :
    unicodeSpanSha256.length = 64 ∧ longTagSha256.length = 64 ∧
      longDigitsSha256.length = 64 := by decide

/-! ## Layout-helper denotations -/

/-- A pointer/length span as the Zig source returns it: the start offset is
relative to the object bytes for the in-place reads, and an interpreter-returned
span uses its own pointer value as `start`. -/
structure SpanRef where
  start : Nat
  length : Nat
deriving Repr, DecidableEq

/-- Read the little-endian `usize` word at byte offset `off` of an object byte
view (the pinned target is little-endian, `CpythonLayout.littleEndian`). -/
def readLEWord (bytes : Nat → UInt8) (off : Nat) : Nat :=
  (List.range 8).foldl
    (fun acc k => acc + (bytes (off + k)).toNat * 256 ^ k) 0

/-- The source `longTag` reads `@sizeOf(PyObject)` bytes past the object head. -/
def longTagModel (L : CpythonLayout) (bytes : Nat → UInt8) : Nat :=
  readLEWord bytes L.object.objectSize

/-- The literal `@sizeOf(PyObject)` word read in the shipped source. -/
def longTagSource (bytes : Nat → UInt8) : Nat :=
  readLEWord bytes 16

/-- The source `longTag` denotation: under the layout assumptions the word is
the object's 8-byte tag at offset 16. -/
theorem longTag_source_denotation (L : CpythonLayout) (hL : L.Assumptions)
    (bytes : Nat → UInt8) :
    longTagModel L bytes = longTagSource bytes ∧
      longTagSource bytes = readLEWord bytes L.long.tagOffset ∧
      longTagSource bytes = readLEWord bytes 16 := by
  obtain ⟨hObj, -, -, hLong, -, -, -, -, -, -⟩ := hL
  obtain ⟨-, -, -, -, hObjSize⟩ := hObj
  obtain ⟨hTagOff, -, -, -, -, -, -, -, -, -, -⟩ := hLong
  unfold longTagModel longTagSource
  rw [hObjSize, hTagOff]
  exact ⟨rfl, rfl, rfl⟩

/-- The source `longDigits` pointer offset is `@sizeOf(PyObject)` plus
`@sizeOf(usize)`. -/
def longDigitsOffsetModel (L : CpythonLayout) : Nat :=
  L.object.objectSize + L.pointerSize

/-- The literal `@sizeOf(PyObject) + @sizeOf(usize)` offset. -/
def longDigitsSourceOffset : Nat := 16 + 8

/-- The source `longDigits` denotation: the returned pointer is the base-2^30
digit array at offset 24 under the pinned long layout. -/
theorem longDigits_source_denotation (L : CpythonLayout) (hL : L.Assumptions) :
    longDigitsOffsetModel L = longDigitsSourceOffset ∧
      longDigitsSourceOffset = L.long.digitsOffset ∧
      longDigitsSourceOffset = 24 := by
  obtain ⟨hObj, -, -, hLong, -, -, -, -, hPtr, -⟩ := hL
  obtain ⟨-, -, -, -, hObjSize⟩ := hObj
  obtain ⟨-, -, hDigitsOff, -, -, -, -, -, -, -, -⟩ := hLong
  unfold longDigitsOffsetModel longDigitsSourceOffset
  rw [hObjSize, hPtr, hDigitsOff]
  exact ⟨rfl, rfl, rfl⟩

/-- The layout-level compact Unicode span selection: measured ASCII and unit
offsets, the object's `state`/`length` fields, the cached pointer/length pair,
and the interpreter fallback.  The compact ASCII length is the object's
nonnegative `head.length` (`Nat`), so the source `@intCast` is exact on valid
compact objects. -/
def unicodeSpanModel (L : CpythonLayout) (asciiOff unitsOff : Nat)
    (state : Nat) (headLength : Nat) (cachedPtr : Option Nat)
    (cachedLength : Int) (fallback : Option SpanRef) : Option SpanRef :=
  if asciiOff ≠ 0 ∧ (state &&& L.unicode.compactStateBit) ≠ 0 then
    if (state &&& L.unicode.asciiStateBit) ≠ 0 then
      some { start := asciiOff, length := headLength }
    else if 2 * L.pointerSize ≤ unitsOff then
      match cachedPtr with
      | none => fallback
      | some p =>
          if 0 ≤ cachedLength then
            some { start := p, length := cachedLength.toNat }
          else fallback
    else fallback
  else fallback

/-- The literal source branch tree with the shipped constants `unicode_ascii`
= 64, `unicode_compact` = 32, and `2 * @sizeOf(usize)` = 16. -/
def unicodeSpanSourceModel (asciiOff unitsOff : Nat) (state : Nat)
    (headLength : Nat) (cachedPtr : Option Nat) (cachedLength : Int)
    (fallback : Option SpanRef) : Option SpanRef :=
  if asciiOff ≠ 0 ∧ (state &&& 32) ≠ 0 then
    if (state &&& 64) ≠ 0 then
      some { start := asciiOff, length := headLength }
    else if 2 * 8 ≤ unitsOff then
      match cachedPtr with
      | none => fallback
      | some p =>
          if 0 ≤ cachedLength then
            some { start := p, length := cachedLength.toNat }
          else fallback
    else fallback
  else fallback

/-- The branch result of `unicodeSpan` agrees with the layout-indexed model
when the measured offsets lie at the pinned layout data positions. -/
theorem unicodeSpan_source_denotation (L : CpythonLayout) (hL : L.Assumptions)
    (asciiOff unitsOff : Nat) (state : Nat) (headLength : Nat)
    (cachedPtr : Option Nat) (cachedLength : Int)
    (fallback : Option SpanRef) :
    unicodeSpanModel L asciiOff unitsOff state headLength cachedPtr
        cachedLength fallback =
      unicodeSpanSourceModel asciiOff unitsOff state headLength cachedPtr
        cachedLength fallback := by
  obtain ⟨-, -, -, -, hUni, -, -, -, hPtr, -⟩ := hL
  obtain ⟨-, -, -, -, -, hAsciiBit, hCompactBit, -, -, -, -, -⟩ := hUni
  unfold unicodeSpanModel unicodeSpanSourceModel
  rw [hPtr]
  simp only [hAsciiBit, hCompactBit]

/-- The source field offsets `unicodeSpan` reads: length 16, state 32, cached
pointer at `unitsOffset - 8` and cached length at `unitsOffset - 16` under the
pinned compact-header layout. -/
theorem unicodeSpan_field_offsets (L : CpythonLayout) (hL : L.Assumptions) :
    L.unicode.lengthOffset = 16 ∧ L.unicode.stateOffset = 32 ∧
      L.unicode.asciiDataOffset = 40 ∧ L.unicode.asciiAltDataOffset = 48 ∧
      L.unicode.unitsDataOffset = 56 ∧
      L.unicode.unitsDataOffset - L.pointerSize = L.unicode.utf8PointerOffset ∧
      L.unicode.unitsDataOffset - 2 * L.pointerSize = L.unicode.utf8LengthOffset ∧
      2 * L.pointerSize = 16 ∧
      L.unicode.asciiStateBit = 64 ∧ L.unicode.compactStateBit = 32 := by
  obtain ⟨-, -, -, -, hUni, -, -, -, hPtr, -⟩ := hL
  obtain ⟨hLen, -, hState, -, -, hAsciiBit, hCompactBit, hAsciiData, hAlt,
    hUnits, hUtf8Len, hUtf8Ptr⟩ := hUni
  refine ⟨hLen, hState, hAsciiData, hAlt, hUnits, ?_, ?_, ?_, hAsciiBit, hCompactBit⟩
  · rw [hUnits, hUtf8Ptr, hPtr]
  · rw [hUnits, hUtf8Len, hPtr]
  · rw [hPtr]

/-- Closed witnesses: an ASCII compact string reads at offset 40 with its length,
a compact non-ASCII cached string reads the cached pointer/length pair, a zero
ASCII offset falls back to the interpreter, and the long helpers name offsets
16 and 24. -/
theorem witness_layout_helpers :
    longTagSource (fun k => if k = 16 then 5 else 0) = 5 ∧
    longDigitsSourceOffset = 24 ∧
    unicodeSpanSourceModel 40 56 96 3 none 0 none =
      some { start := 40, length := 3 } ∧
    unicodeSpanSourceModel 40 56 32 2 (some 100) 4 none =
      some { start := 100, length := 4 } ∧
    unicodeSpanSourceModel 0 56 96 3 none 0 (some { start := 7, length := 1 }) =
      some { start := 7, length := 1 } := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  unfold longTagSource readLEWord
  decide

#print axioms layoutSource_pin_shape
#print axioms longTag_source_denotation
#print axioms longDigits_source_denotation
#print axioms unicodeSpan_source_denotation
#print axioms unicodeSpan_field_offsets
#print axioms witness_layout_helpers

end Zigolean.CPython
