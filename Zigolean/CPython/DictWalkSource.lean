/-
Source-level denotation for the shipped `DictWalker` in
`python/src/zigolean_json_ext.zig` (`DictWalker.init` and `DictWalker.next`).

The slice is pinned by exact text and SHA-256 digest.  The model keeps the
combined-table gate from `CpythonLayout.dict` (no split values, combined keys,
non-split kind, at least 8 index bytes, non-negative entry count), computes the
entries start as the keys object's `dk_indices` offset plus `2^log2_index_bytes`,
and walks the entry array in insertion order skipping slots whose value or key
is null.  Split or unknown tables delegate to `PyDict_Next`, where a nonzero
return with a missing key or value is `error.PyFailure`.  The entry start
offset is proved from the pinned `PyDictLayout` assumptions; the interpreter's
own `PyDict_Next` iteration state and the raw entry memory remain the external
X4 boundary.  `Encoder.Checks` verifies the source pin anchors and digest
shape.
-/
import Zigolean.CPython.Layout
import Zigolean.Theory.ZigSubset.Encoder.Relation

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zigolean.CPython

open Zigolean.Theory.ZigSubset.Encoder

/-! ## Pinned source slice -/

/-- Exact text of `DictWalker`
(`python/src/zigolean_json_ext.zig:2374-2435`),
sha256 `05e46509b0e9441fb42dbe62daace8cecd8f50e00d8731a9509d9424ed8f3990`. -/
def dictWalkerSourceText : String :=
  "const DictWalker = struct {\n" ++
  "    obj: *PyObject,\n" ++
  "    head: *const PyDictPrefix,\n" ++
  "    /// `dict_keys_unicode` or `dict_keys_general` for the in-place table;\n" ++
  "    /// any other value selects the interpreter iterator.\n" ++
  "    fast_kind: u8 = dict_keys_split,\n" ++
  "    entries: [*]u8 = undefined,\n" ++
  "    count: usize = 0,\n" ++
  "    index: usize = 0,\n" ++
  "    pos: isize = 0,\n" ++
  "\n" ++
  "    fn init(obj: *PyObject) DictWalker {\n" ++
  "        const head: *const PyDictPrefix = @ptrCast(obj);\n" ++
  "        var walker = DictWalker{ .obj = obj, .head = head };\n" ++
  "        if (head.ma_values == null) {\n" ++
  "            if (head.ma_keys) |keys| {\n" ++
  "                if (keys.dk_kind != dict_keys_split and keys.dk_log2_index_bytes >= 3 and\n" ++
  "                    keys.dk_nentries >= 0)\n" ++
  "                {\n" ++
  "                    const indices: [*]u8 = @ptrCast(&keys.dk_indices);\n" ++
  "                    walker.entries = indices +\n" ++
  "                        (@as(usize, 1) << @as(u6, @intCast(keys.dk_log2_index_bytes)));\n" ++
  "                    walker.count = @intCast(keys.dk_nentries);\n" ++
  "                    walker.fast_kind = keys.dk_kind;\n" ++
  "                }\n" ++
  "            }\n" ++
  "        }\n" ++
  "        return walker;\n" ++
  "    }\n" ++
  "\n" ++
  "    fn next(self: *DictWalker) EncodeFailure!?DictPair {\n" ++
  "        if (self.fast_kind == dict_keys_unicode) {\n" ++
  "            const entries: [*]PyDictUnicodeEntry = @ptrCast(@alignCast(self.entries));\n" ++
  "            while (self.index < self.count) {\n" ++
  "                const index = self.index;\n" ++
  "                self.index += 1;\n" ++
  "                const value = entries[index].me_value orelse continue;\n" ++
  "                const key = entries[index].me_key orelse continue;\n" ++
  "                return .{ .key = key, .value = value };\n" ++
  "            }\n" ++
  "            return null;\n" ++
  "        }\n" ++
  "        if (self.fast_kind == dict_keys_general) {\n" ++
  "            const entries: [*]PyDictKeyEntry = @ptrCast(@alignCast(self.entries));\n" ++
  "            while (self.index < self.count) {\n" ++
  "                const index = self.index;\n" ++
  "                self.index += 1;\n" ++
  "                const value = entries[index].me_value orelse continue;\n" ++
  "                const key = entries[index].me_key orelse continue;\n" ++
  "                return .{ .key = key, .value = value };\n" ++
  "            }\n" ++
  "            return null;\n" ++
  "        }\n" ++
  "        var key_obj: ?*PyObject = null;\n" ++
  "        var value_obj: ?*PyObject = null;\n" ++
  "        if (PyDict_Next(self.obj, &self.pos, &key_obj, &value_obj) == 0) return null;\n" ++
  "        return .{\n" ++
  "            .key = key_obj orelse return error.PyFailure,\n" ++
  "            .value = value_obj orelse return error.PyFailure,\n" ++
  "        };\n" ++
  "    }\n" ++
  "};\n"

def dictWalkerSha256 : String :=
  "05e46509b0e9441fb42dbe62daace8cecd8f50e00d8731a9509d9424ed8f3990"

theorem dictWalkerSource_pin_shape : dictWalkerSha256.length = 64 := by decide

/-! ## Combined-table gate and init state -/

/-- The `dict` observations the source gate reads. -/
structure DictGateObs where
  valuesPresent : Bool
  keysPresent : Bool
  kind : Nat
  log2IndexBytes : Nat
  nentries : Int
deriving Repr, DecidableEq

/-- The source init gate: no split values, keys present, non-split kind, at
least 8 index bytes (`log2 >= 3`), and a non-negative entry count. -/
def dictGateAccepts (L : PyDictLayout) (o : DictGateObs) : Bool :=
  (!o.valuesPresent) && o.keysPresent && (o.kind != L.splitKind) &&
    decide (3 ≤ o.log2IndexBytes) && decide (0 ≤ o.nentries)

/-- The walker's fields at the source init site. -/
structure DictWalkerState where
  fastKind : Nat := 2
  entriesOffset : Nat := 0
  count : Nat := 0
  index : Nat := 0
  pos : Int := 0
deriving Repr, DecidableEq

/-- Source `DictWalker.init`: the gate fills the entries pointer, count and
fast kind; otherwise the default split kind and zero count select the
interpreter iterator. -/
def dictWalkerInitSource (L : PyDictLayout) (o : DictGateObs) : DictWalkerState :=
  if dictGateAccepts L o then
    { fastKind := o.kind
      entriesOffset := L.keysIndicesOffset + (1 <<< o.log2IndexBytes)
      count := o.nentries.toNat
      index := 0
      pos := 0 }
  else
    { fastKind := L.splitKind, entriesOffset := 0, count := 0, index := 0, pos := 0 }

theorem dictWalkerInit_source_accepted (L : PyDictLayout) (o : DictGateObs)
    (h : dictGateAccepts L o = true) :
    (dictWalkerInitSource L o).fastKind = o.kind ∧
      (dictWalkerInitSource L o).count = o.nentries.toNat ∧
      (dictWalkerInitSource L o).entriesOffset =
        L.keysIndicesOffset + (1 <<< o.log2IndexBytes) := by
  unfold dictWalkerInitSource
  simp [h]

theorem dictWalkerInit_source_rejected (L : PyDictLayout) (o : DictGateObs)
    (h : dictGateAccepts L o = false) :
    (dictWalkerInitSource L o).fastKind = L.splitKind ∧
      (dictWalkerInitSource L o).count = 0 ∧
      (dictWalkerInitSource L o).entriesOffset = 0 := by
  unfold dictWalkerInitSource
  simp [h]

/-- Under the pinned dict layout the accepted entries start is the
`dk_indices` offset (32) plus the index-table width `2^log2_index_bytes`. -/
theorem dictWalkerInit_entriesOffset_layout (L : PyDictLayout) (o : DictGateObs)
    (hL : L.Assumptions) (h : dictGateAccepts L o = true) :
    (dictWalkerInitSource L o).entriesOffset = 32 + (1 <<< o.log2IndexBytes) := by
  rcases hL with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hIdx, _, _, _⟩
  unfold dictWalkerInitSource
  simp [h, hIdx]

/-- The pinned entry strides the combined-table readers use. -/
theorem dictWalker_entry_sizes (L : PyDictLayout) (hL : L.Assumptions) :
    L.unicodeEntrySize = 16 ∧ L.generalEntrySize = 24 := by
  rcases hL with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hGen, hUni, _⟩
  exact ⟨hUni, hGen⟩

/-! ## Table traversal -/

/-- One entry's observed key and value slots; either may be absent. -/
structure DictEntryObs where
  key : Option Nat
  value : Option Nat
deriving Repr, DecidableEq

/-- The combined-table scan in source order: inspect value first and skip on
null, then inspect key and skip on null, otherwise return the pair.  The
second result component is the advanced index. -/
def dictFastNextList : List DictEntryObs → Nat → Option (Nat × Nat) × Nat
  | [], idx => (none, idx)
  | e :: rest, idx =>
      match e.value with
      | none =>
          let r := dictFastNextList rest (idx + 1)
          (r.1, r.2)
      | some v =>
          match e.key with
          | none =>
              let r := dictFastNextList rest (idx + 1)
              (r.1, r.2)
          | some k => (some (k, v), idx + 1)

theorem dictFastNextList_none (xs : List DictEntryObs) (idx : Nat)
    (h : (dictFastNextList xs idx).1 = none) :
    (dictFastNextList xs idx).2 = idx + xs.length ∧
      ∀ e ∈ xs, e.value = none ∨ e.key = none := by
  induction xs generalizing idx with
  | nil =>
      simp [dictFastNextList]
  | cons e rest ih =>
      cases hv : e.value with
      | none =>
          have hrest : (dictFastNextList rest (idx + 1)).1 = none := by
            simpa [dictFastNextList, hv] using h
          have hrec := ih (idx + 1) hrest
          constructor
          · simp only [dictFastNextList, hv, List.length_cons]
            rw [hrec.1]
            omega
          · intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact Or.inl hv
            · exact hrec.2 x hx
      | some v =>
          cases hk : e.key with
          | none =>
              have hrest : (dictFastNextList rest (idx + 1)).1 = none := by
                simpa [dictFastNextList, hv, hk] using h
              have hrec := ih (idx + 1) hrest
              constructor
              · simp only [dictFastNextList, hv, hk, List.length_cons]
                rw [hrec.1]
                omega
              · intro x hx
                simp only [List.mem_cons] at hx
                rcases hx with rfl | hx
                · exact Or.inr hk
                · exact hrec.2 x hx
          | some k =>
              simp [dictFastNextList, hv, hk] at h

theorem dictFastNextList_some (xs : List DictEntryObs) (idx : Nat)
    (p : Nat × Nat) (h : (dictFastNextList xs idx).1 = some p) :
    ∃ pre e post, xs = pre ++ e :: post ∧
      (∀ x ∈ pre, x.value = none ∨ x.key = none) ∧
      e.key = some p.1 ∧ e.value = some p.2 ∧
      (dictFastNextList xs idx).2 = idx + pre.length + 1 := by
  induction xs generalizing idx p with
  | nil =>
      simp [dictFastNextList] at h
  | cons e rest ih =>
      cases hv : e.value with
      | none =>
          have hrest : (dictFastNextList rest (idx + 1)).1 = some p := by
            simpa [dictFastNextList, hv] using h
          rcases ih (idx + 1) p hrest with ⟨pre, e', post, hsplit, hpre, hek, hev, hpos⟩
          refine ⟨e :: pre, e', post, ?_, ?_, hek, hev, ?_⟩
          · simp [hsplit]
          · intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact Or.inl hv
            · exact hpre x hx
          · simp only [dictFastNextList, hv, List.length_cons]
            rw [hpos]
            omega
      | some v =>
          cases hk : e.key with
          | none =>
              have hrest : (dictFastNextList rest (idx + 1)).1 = some p := by
                simpa [dictFastNextList, hv, hk] using h
              rcases ih (idx + 1) p hrest with ⟨pre, e', post, hsplit, hpre, hek, hev, hpos⟩
              refine ⟨e :: pre, e', post, ?_, ?_, hek, hev, ?_⟩
              · simp [hsplit]
              · intro x hx
                simp only [List.mem_cons] at hx
                rcases hx with rfl | hx
                · exact Or.inr hk
                · exact hpre x hx
              · simp only [dictFastNextList, hv, hk, List.length_cons]
                rw [hpos]
                omega
          | some k =>
              have hp : p = (k, v) := by
                have h' : (k, v) = p := by
                  simpa [dictFastNextList, hv, hk] using h
                exact h'.symm
              subst p
              refine ⟨[], e, rest, ?_, ?_, ?_, ?_, ?_⟩
              · simp
              · intro x hx
                simp at hx
              · simpa using hk
              · simpa using hv
              · simp [dictFastNextList, hv, hk]

/-- The fallback `PyDict_Next` call outcome. -/
inductive DictNextOutcome where
  | exhausted
  | pair (key : Option Nat) (value : Option Nat) (nextPos : Int)
deriving Repr, DecidableEq

/-- The bounded source scan slice: at most `count - index` entries from the
current index, matching the source `while (self.index < self.count)` loop (and
empty when the index has reached or passed the count). -/
def dictWalkerFastSlice (entries : List DictEntryObs) (st : DictWalkerState) :
    List DictEntryObs :=
  (entries.drop st.index).take (st.count - st.index)

/-- Source `DictWalker.next`: the two combined-table kinds walk the bounded
entry slice from the current index, advancing past skipped null slots and
returning the first key/value pair or `null`; other kinds call `PyDict_Next`,
returning `null` at exhaustion and `error.PyFailure` if a nonzero return lacks
a key or value. -/
def dictWalkerNextSource (st : DictWalkerState) (entries : List DictEntryObs)
    (fallback : DictNextOutcome) :
    Except SourceError (Option (Nat × Nat) × DictWalkerState) :=
  if st.fastKind = 1 ∨ st.fastKind = 0 then
    let r := dictFastNextList (dictWalkerFastSlice entries st) st.index
    .ok (r.1, { st with index := r.2 })
  else
    match fallback with
    | .exhausted => .ok (none, st)
    | .pair k v nextPos =>
        match k, v with
        | some k, some v => .ok (some (k, v), { st with pos := nextPos })
        | _, _ => .error .pyFailure

theorem list_take_length_le : ∀ (n : Nat) (l : List DictEntryObs),
    (l.take n).length ≤ n
  | 0, _ => by simp
  | n + 1, [] => by simp
  | n + 1, _ :: xs => by
      simpa using Nat.succ_le_succ (list_take_length_le n xs)

theorem dictWalkerNext_fast_none_spec (st : DictWalkerState)
    (entries : List DictEntryObs) (fallback : DictNextOutcome)
    (hkind : st.fastKind = 1 ∨ st.fastKind = 0)
    (hnone : (dictFastNextList (dictWalkerFastSlice entries st) st.index).1 = none) :
    dictWalkerNextSource st entries fallback =
      .ok (none, { st with index :=
        st.index + (dictWalkerFastSlice entries st).length }) ∧
      ∀ e ∈ dictWalkerFastSlice entries st, e.value = none ∨ e.key = none := by
  have hspec := dictFastNextList_none (dictWalkerFastSlice entries st) st.index hnone
  constructor
  · unfold dictWalkerNextSource
    simp [hkind, hnone, hspec.1]
  · exact hspec.2

theorem dictWalkerNext_fast_some_spec (st : DictWalkerState)
    (entries : List DictEntryObs) (fallback : DictNextOutcome) (p : Nat × Nat)
    (hkind : st.fastKind = 1 ∨ st.fastKind = 0)
    (hsome : (dictFastNextList (dictWalkerFastSlice entries st) st.index).1 = some p) :
    ∃ pre e post, dictWalkerFastSlice entries st = pre ++ e :: post ∧
      (∀ x ∈ pre, x.value = none ∨ x.key = none) ∧
      e.key = some p.1 ∧ e.value = some p.2 ∧
      dictWalkerNextSource st entries fallback =
        .ok (some p, { st with index := st.index + pre.length + 1 }) := by
  rcases dictFastNextList_some (dictWalkerFastSlice entries st) st.index p hsome with
    ⟨pre, e, post, hsplit, hpre, hek, hev, hpos⟩
  refine ⟨pre, e, post, hsplit, hpre, hek, hev, ?_⟩
  unfold dictWalkerNextSource
  simp [hkind, hsome, hpos]

/-- The bounded-slice traversal cannot advance past the walker's count: when
the current index is within the count, any returned pair leaves the final index
at or before `count`. -/
theorem dictWalkerNext_fast_some_bound (st : DictWalkerState)
    (entries : List DictEntryObs) (fallback : DictNextOutcome) (p : Nat × Nat)
    (hkind : st.fastKind = 1 ∨ st.fastKind = 0)
    (hidx : st.index ≤ st.count)
    (hsome : (dictFastNextList (dictWalkerFastSlice entries st) st.index).1 = some p) :
    ∃ newIndex, newIndex ≤ st.count ∧
      dictWalkerNextSource st entries fallback =
        .ok (some p, { st with index := newIndex }) := by
  rcases dictWalkerNext_fast_some_spec st entries fallback p hkind hsome with
    ⟨pre, e, post, hsplit, hpre, hek, hev, hnext⟩
  refine ⟨st.index + pre.length + 1, ?_, hnext⟩
  have hlen : pre.length + 1 ≤ (dictWalkerFastSlice entries st).length := by
    rw [hsplit]
    simp only [List.length_append, List.length_cons]
    omega
  have htake : (dictWalkerFastSlice entries st).length ≤ st.count - st.index := by
    unfold dictWalkerFastSlice
    exact list_take_length_le _ _
  omega

theorem dictWalkerNext_fallback_exhausted (st : DictWalkerState)
    (entries : List DictEntryObs)
    (hkind : ¬ (st.fastKind = 1 ∨ st.fastKind = 0)) :
    dictWalkerNextSource st entries .exhausted = .ok (none, st) := by
  unfold dictWalkerNextSource
  simp [hkind]

theorem dictWalkerNext_fallback_pair (st : DictWalkerState)
    (entries : List DictEntryObs) (k v : Nat) (nextPos : Int)
    (hkind : ¬ (st.fastKind = 1 ∨ st.fastKind = 0)) :
    dictWalkerNextSource st entries (.pair (some k) (some v) nextPos) =
      .ok (some (k, v), { st with pos := nextPos }) := by
  unfold dictWalkerNextSource
  simp [hkind]

theorem dictWalkerNext_fallback_missing_key (st : DictWalkerState)
    (entries : List DictEntryObs) (v : Nat) (nextPos : Int)
    (hkind : ¬ (st.fastKind = 1 ∨ st.fastKind = 0)) :
    dictWalkerNextSource st entries (.pair none (some v) nextPos) =
      .error .pyFailure := by
  unfold dictWalkerNextSource
  simp [hkind]

theorem dictWalkerNext_fallback_missing_value (st : DictWalkerState)
    (entries : List DictEntryObs) (k : Nat) (nextPos : Int)
    (hkind : ¬ (st.fastKind = 1 ∨ st.fastKind = 0)) :
    dictWalkerNextSource st entries (.pair (some k) none nextPos) =
      .error .pyFailure := by
  unfold dictWalkerNextSource
  simp [hkind]

#print axioms dictWalkerSource_pin_shape
#print axioms dictWalkerInit_source_accepted
#print axioms dictWalkerInit_source_rejected
#print axioms dictWalkerInit_entriesOffset_layout
#print axioms dictWalker_entry_sizes
#print axioms dictFastNextList_none
#print axioms dictFastNextList_some
#print axioms list_take_length_le
#print axioms dictWalkerNext_fast_none_spec
#print axioms dictWalkerNext_fast_some_spec
#print axioms dictWalkerNext_fast_some_bound
#print axioms dictWalkerNext_fallback_exhausted
#print axioms dictWalkerNext_fallback_pair
#print axioms dictWalkerNext_fallback_missing_key
#print axioms dictWalkerNext_fallback_missing_value

end Zigolean.CPython
