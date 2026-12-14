/-
The source-level compact-Unicode write boundary.

`zigolean_dom.zig` fills a fresh `PyUnicode_New` object in place:
`newAsciiString` writes `len` bytes at `@sizeOf(PyASCIIObject)` (40), and
`newUnicodeKnown` writes `nchars` code units at
`@sizeOf(PyCompactUnicodeObject)` (56) on its compact-width branches.  The
interpreter owns the allocation; this module states the byte-extent contract
the write requires (`UnicodeStorageAt`), proves the source write addresses are
inside that extent for these two writers, and proves that a failed
`PyUnicode_New` returns before either writer runs.  The ASCII-width delegation
of `newUnicodeKnown` and `newUnicodeFromCodes` are not separately instantiated
here.  The C4 layout structures (`PyUnicodeLayout`, `StrKind.ofMaxChar`) are
reused unchanged; the interpreter and allocator stay X4/X5.
-/
import Zigolean.CPython.Layout
import Zigolean.CPython.Api
import Zigolean.Theory.ZigSubset.MemoryModel

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zigolean.MemoryBridge

open LeanLLVM.JSON
open Zigolean.CPython
open Zigolean.Theory.ZigSubset.MemoryModel

/-- The allocation extent and pointer shape a compact-Unicode write relies on:
a live `.cpython` cell of exactly `dataOffset + nchars * unitSize` bytes, a
mutable width-one pointer at offset zero, and matching generation. -/
def UnicodeStorageAt (L : PyUnicodeLayout) (m : Mem) (p : Ptr)
    (dataOffset unitSize nchars : Nat) : Prop :=
  ∃ cell : Cell, m.cells p.prov.id = some cell ∧ cell.gen = p.prov.gen ∧
    cell.owner = .cpython ∧ p.offset = 0 ∧ p.width = 1 ∧ p.isConst = false ∧
    cell.extent = dataOffset + nchars * unitSize

/-- A byte range at `base` is writable through `p`: same cell and generation,
non-const pointer, and an extent covering the range. -/
def BytesWritable (m : Mem) (p : Ptr) (base width : Nat) : Prop :=
  ∃ c : Cell, m.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧
    p.width = 1 ∧ p.isConst = false ∧ p.offset + base + width ≤ c.extent

/-- Any in-extent byte store at the source address has a successful M1 store. -/
theorem Ptr.storeByte?_exists {m : Mem} {p : Ptr} {base v : Nat}
    (h : BytesWritable m p base 1) :
    ∃ m' : Mem, p.store? m base v = .ok m' := by
  obtain ⟨c, hc, hgen, hwid, hconst, hbound⟩ := h
  refine ⟨m.setCell p.prov.id (c.writeBytes (p.offset + base * p.width) v p.width),
    (Ptr.store?_eq_ok_iff hc).mpr ⟨hconst, hgen, ?_, rfl⟩⟩
  simpa [hwid] using hbound

/-- A successful single store preserves the source object's extent contract
for every later byte in the same allocation. -/
theorem Ptr.storeByte?_preserves_writable {m m' : Mem} {p : Ptr} {base v j : Nat}
    (h : p.store? m base v = .ok m') (hw : p.width = 1)
    (hj : BytesWritable m p j 1) : BytesWritable m' p j 1 := by
  obtain ⟨c, hc, hgen, hwid, hconst, hbound⟩ := hj
  obtain ⟨c₀, hc₀, hconst₀, hgen₀, hle₀, hm'⟩ := p.store?_ok_shape h
  rw [hm']
  refine ⟨c₀.writeBytes (p.offset + base * p.width) v p.width, by simp [Mem.setCell],
    by rw [Cell.writeBytes_gen]; exact hgen₀, hwid, hconst₀, ?_⟩
  have hcc : c = c₀ := by
    rw [hc] at hc₀
    exact Option.some.inj hc₀
  rw [Cell.writeBytes_extent, ← hcc]
  exact hbound

/-- The ASCII writer's addresses: for a fresh `PyUnicode_New(len, 0x7F)`
object, every copied byte at `asciiHeaderSize + k`, `k < len`, lies in the
allocation. -/
theorem newAsciiString_write_bounds {L : PyUnicodeLayout} {m : Mem} {p : Ptr}
    {len : Nat} (hL : L.Assumptions)
    (hs : UnicodeStorageAt L m p L.asciiHeaderSize 1 len) :
    ∀ k, k < len → BytesWritable m p (L.asciiHeaderSize + k) 1 := by
  intro k hk
  obtain ⟨cell, hc, hgen, howner, hoff, hwid, hmut, hext⟩ := hs
  refine ⟨cell, hc, hgen, hwid, hmut, ?_⟩
  rw [hoff, hext]
  omega

/-- The compact writer's addresses: for `nchars` code units of width
`unitSize` after the compact header, every unit byte lies in the allocation. -/
theorem newUnicodeKnown_write_bounds {L : PyUnicodeLayout} {m : Mem} {p : Ptr}
    {nchars unitSize : Nat} (hs : UnicodeStorageAt L m p L.compactHeaderSize unitSize nchars) :
    ∀ o, o < nchars → ∀ j, j < unitSize →
      BytesWritable m p (L.compactHeaderSize + o * unitSize + j) 1 := by
  intro o ho j hj
  obtain ⟨cell, hc, hgen, howner, hoff, hwid, hmut, hext⟩ := hs
  refine ⟨cell, hc, hgen, hwid, hmut, ?_⟩
  rw [hoff, hext]
  have : o * unitSize + j < nchars * unitSize := by
    calc o * unitSize + j < o * unitSize + unitSize := Nat.add_lt_add_left hj _
      _ = (o + 1) * unitSize := (Nat.succ_mul o unitSize).symm
      _ ≤ nchars * unitSize := Nat.mul_le_mul_right unitSize (Nat.succ_le_of_lt ho)
  omega

/-- The `PyUnicode_New` width selection used by the source code: the three
compact widths and their header offsets.  `unicodeWidth` in
`zigolean_dom.zig` clamps a past-range `maxchar` (which a validated body cannot
produce) to `0x10FFFF`. -/
def unicodeUnitSize : StrKind → Nat
  | .ascii => 1
  | .latin1 => 1
  | .bmp => 2
  | .ucs4 => 4

def unicodeDataOffset (L : PyUnicodeLayout) : StrKind → Nat
  | .ascii => L.asciiHeaderSize
  | .latin1 => L.compactHeaderSize
  | .bmp => L.compactHeaderSize
  | .ucs4 => L.compactHeaderSize

theorem unicodeKind_layout {L : PyUnicodeLayout} (hL : L.Assumptions)
    (maxchar : Nat) :
    let k := StrKind.ofMaxChar maxchar
    unicodeDataOffset L k = (if k = .ascii then L.asciiHeaderSize else L.compactHeaderSize) ∧
      unicodeUnitSize k = (match k with
        | .ascii => 1 | .latin1 => 1 | .bmp => 2 | .ucs4 => 4) := by
  unfold StrKind.ofMaxChar
  by_cases h1 : maxchar ≤ 0x7F
  · simp [unicodeDataOffset, unicodeUnitSize, h1]
  · by_cases h2 : maxchar ≤ 0xFF
    · simp [unicodeDataOffset, unicodeUnitSize, h1, h2]
    · by_cases h3 : maxchar ≤ 0xFFFF
      · simp [unicodeDataOffset, unicodeUnitSize, h1, h2, h3]
      · simp [unicodeDataOffset, unicodeUnitSize, h1, h2, h3]

/-- A failed `PyUnicode_New` leaves the invocation's heap untouched, so the
source writer is never entered. -/
theorem unicodeNew_failure_no_write {E : Env} {s t : Invocation} {size maxchar : Int}
    {r : ApiResult} {out : List Arg} {e : PyErr}
    (hpost : (unicodeNew E).postErr s [.num size, .num maxchar] r out e t) :
    e = ⟨.memory, "PyUnicode_New", none, none⟩ ∧ t = s.raise e := by
  unfold unicodeNew at hpost
  obtain ⟨hr, hout, he, ht⟩ := hpost
  rw [he]
  exact ⟨rfl, ht⟩

/-- The source `newAsciiString` write path: every byte store it attempts lies
inside the allocation and has a successful M1 store. -/
theorem newAsciiString_stores_succeed {L : PyUnicodeLayout} {m : Mem} {p : Ptr}
    {len : Nat} (hL : L.Assumptions)
    (hs : UnicodeStorageAt L m p L.asciiHeaderSize 1 len) :
    ∀ k, k < len → ∃ m' : Mem, p.store? m (L.asciiHeaderSize + k) 0 = .ok m' := by
  intro k hk
  exact Ptr.storeByte?_exists (newAsciiString_write_bounds hL hs k hk)

end Zigolean.MemoryBridge
