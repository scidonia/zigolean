/-
Multiplicity-aware dict ownership contracts and one-occurrence release.

`DictRefs` states the shipped `newDictFromRefs` pair steps under the
single-owner `Invocation.Safe` set and the all-occurrence `s.release`.  A
multiplicity-safe invocation may own the same key or value more than once; one
`Py_DecRef` discharges exactly one occurrence.  This module derives the
multiplicity-safe fresh-key dict insert, known-hash success and one-occurrence
pair cleanup facts, using `Invocation.releaseOne`/`decRefOne` and preserving
`Invocation.MultiSafe`.

Residual wall: the duplicate-key replacement step (`Heap.dictReplace`) under
multiplicity ownership is not proved here; `DictRefs.dictSource_pair_replace`
and its loop remain under the single-owner `Invocation.Safe` discipline.
-/
import Zigolean.MemoryBridge.DictRefs
import Zigolean.CPython.Multiplicity
import Zigolean.CPython.MultiRelease
import Zigolean.CPython.Ownership
import Zigolean.CPython.Api
import Zigolean.CPython.Allocator
import Zigolean.CPython.Private
import Zigolean.CPython.MultiplicityChecks

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zigolean.MemoryBridge

open LeanLLVM.JSON
open Zigolean.CPython

private def eraseStep (acc : List ObjId) (o : ObjId) : List ObjId :=
  if o ∈ acc then acc else o :: acc

private def ownedNodupList (l : List ObjId) : List ObjId :=
  l.foldl eraseStep []

private theorem foldl_erase_nodup (xs ys : List ObjId) (hx : xs.Nodup) :
    (List.foldl (fun acc o => if o ∈ acc then acc else o :: acc) xs ys).Nodup := by
  induction ys generalizing xs with
  | nil => exact hx
  | cons a rest ih =>
      simp only [List.foldl_cons]
      by_cases ha : a ∈ xs
      · rw [if_pos ha]; exact ih xs hx
      · rw [if_neg ha]
        exact ih (a :: xs) (by rw [List.nodup_cons]; exact ⟨ha, hx⟩)

private theorem ownedNodupList_nodup (l : List ObjId) :
    (ownedNodupList l).Nodup :=
  foldl_erase_nodup [] l List.nodup_nil

private theorem foldl_erase_mem (xs ys : List ObjId) (z : ObjId) :
    z ∈ List.foldl eraseStep xs ys ↔ z ∈ xs ∨ z ∈ ys := by
  induction ys generalizing xs with
  | nil =>
      simp [List.foldl_nil, eraseStep]
  | cons a rest ih =>
      simp only [List.foldl_cons]
      change z ∈ List.foldl eraseStep (if a ∈ xs then xs else a :: xs) rest ↔
        z ∈ xs ∨ z ∈ a :: rest
      by_cases ha : a ∈ xs
      · rw [if_pos ha]
        rw [ih xs, List.mem_cons]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | rfl | h)
          · exact Or.inl h
          · exact Or.inl ha
          · exact Or.inr h
      · rw [if_neg ha]
        rw [ih (a :: xs), List.mem_cons, List.mem_cons]
        constructor
        · rintro ((rfl | h) | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | (rfl | h))
          · exact Or.inl (Or.inr h)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr h

private theorem mem_ownedNodupList_iff (l : List ObjId) (o : ObjId) :
    o ∈ ownedNodupList l ↔ o ∈ l := by
  unfold ownedNodupList
  rw [foldl_erase_mem]
  simp

/-- A multiplicity-safe invocation's deduplicated owned list is safe. -/
theorem Invocation.safeOfMultiSafeDedup {S : Singletons} {s : Invocation}
    (hs : Invocation.MultiSafe S s) :
    Invocation.Safe S { s with owned := ownedNodupList s.owned } := by
  rcases hs with ⟨hwf, hexc, hownLive, hbor, hbound⟩
  refine ⟨⟨hwf, hexc, ownedNodupList_nodup s.owned, ?_, ?_, ?_⟩, ?_⟩
  · rw [List.all_eq_true]
    intro o ho
    rw [mem_ownedNodupList_iff] at ho
    exact List.all_eq_true.mp hownLive o ho
  · rw [List.all_eq_true]
    intro o ho
    exact List.all_eq_true.mp hbor.borrowed_live o ho
  · rw [List.all_eq_true]
    intro e he
    rw [decide_eq_true_eq]
    have hb := List.all_eq_true.mp hbound e he
    rw [decide_eq_true_eq] at hb
    have hmult : (if e.1 ∈ ownedNodupList s.owned then (1 : Nat) else 0) ≤
        s.multiplicity e.1 := by
      by_cases hm : e.1 ∈ s.owned
      · have hm' : e.1 ∈ ownedNodupList s.owned :=
          (mem_ownedNodupList_iff s.owned e.1).mpr hm
        rw [if_pos hm']
        exact List.occurs_pos_of_mem hm
      · have hm' : e.1 ∉ ownedNodupList s.owned := by
          rw [mem_ownedNodupList_iff]; exact hm
        rw [if_neg hm']
        exact Nat.zero_le _
    change s.heap.edgeCount e.1 + (if e.1 ∈ ownedNodupList s.owned then 1 else 0) ≤
      e.2.refcnt ∨ e.2.immortal = true
    unfold Invocation.referenceCountMulti at hb
    rcases hb with hle | him
    · left; omega
    · right; exact him
  · refine ⟨hbor.borrowed_nodup, hbor.borrowed_live, ?_⟩
    rw [List.all_eq_true]
    intro o ho
    rw [decide_eq_true_eq]
    exact hbor.not_mem_borrowed_of_mem_owned
      ((mem_ownedNodupList_iff s.owned o).mp ho)

/-- A multiplicity-safe invocation remains multiplicity-safe after inserting a
fresh key into a live dict cell. -/
theorem dictInsert_multiSafe {S : Singletons} {s : Invocation}
    {d k v : ObjId} {es : List (ObjId × ObjId)} {c : HeapObject}
    (hs : Invocation.MultiSafe S s)
    (hd : s.heap.lookup d = some c) (hc : c.obj = .dict es)
    (hk : s.heap.live k = true) (hv : s.heap.live v = true)
    (hkeys : ((es ++ [(k, v)]).map Prod.fst).Nodup)
    (hdistinct : s.heap.keysDistinct (es ++ [(k, v)]) = true) :
    Invocation.MultiSafe S (s.dictInsert d k v) := by
  let s' : Invocation := { s with owned := ownedNodupList s.owned }
  have hs' : Invocation.Safe S s' := Invocation.safeOfMultiSafeDedup hs
  have hsafe := dictInsert_wellFormed (S := S) (s := s') hs' hd hc hk hv hkeys hdistinct
  have hheap : Heap.WellFormed S (s.dictInsert d k v).heap := by
    have hEq : (s'.dictInsert d k v).heap = (s.dictInsert d k v).heap := rfl
    rw [← hEq]
    exact hsafe.1.heap
  rcases hs with ⟨_, hexc, hownLive, hbor, hbound⟩
  have hlive : ∀ x, s.heap.live x = true → (s.dictInsert d k v).heap.live x = true :=
    fun x hx => dictInsert_live (s := s) (d := d) (k := k) (v := v) hx
  refine ⟨hheap, ?_, ?_, ?_, ?_⟩
  · change Invocation.exceptionRefsLive { s with heap := s.heap.dictInsert d k v }
    unfold Invocation.exceptionRefsLive at hexc ⊢
    cases hse : s.err with
    | none => trivial
    | some e =>
        simp only [hse] at hexc ⊢
        constructor
        · cases hv' : e.value with
          | none => trivial
          | some v => simp only [hv'] at hexc ⊢; exact hlive v hexc.1
        · cases ht' : e.traceback with
          | none => trivial
          | some t => simp only [ht'] at hexc ⊢; exact hlive t hexc.2
  · change s.owned.all (fun o => (s.heap.dictInsert d k v).live o) = true
    rw [List.all_eq_true]
    intro o ho
    exact hlive o (List.all_eq_true.mp hownLive o ho)
  · refine ⟨hbor.borrowed_nodup, ?_, hbor.2.2⟩
    change s.borrowed.all (fun o => (s.heap.dictInsert d k v).live o) = true
    rw [List.all_eq_true]
    intro o ho
    exact hlive o (List.all_eq_true.mp hbor.borrowed_live o ho)
  · rw [List.all_eq_true]
    intro e he
    rw [decide_eq_true_eq]
    have hnd' : (s.dictInsert d k v).heap.objects.Nodup := hheap.objects_nodup
    have hlook : (s.dictInsert d k v).heap.lookup e.1 = some e.2 :=
      Heap.lookup_eq_some_of_mem hnd' he
    obtain ⟨e0, hlook0, hrefcnt, himm⟩ :=
      Heap.dictInsert_refcnt (h := s.heap) (d := d) (k := k) (v := v) hd hc e.1 hlook
    have hmem0 : (e.1, e0) ∈ s.heap := Heap.mem_of_lookup hlook0
    have hb := List.all_eq_true.mp hbound (e.1, e0) hmem0
    rw [decide_eq_true_eq] at hb
    have hedge := dictInsert_edgeCount (s := s) (d := d) (k := k) (v := v) hd hc e.1
    have hmult : (s.dictInsert d k v).multiplicity e.1 = s.multiplicity e.1 := by
      unfold Invocation.multiplicity
      change (s.owned.filter (fun x => decide (x = e.1))).length =
        (s.owned.filter (fun x => decide (x = e.1))).length
      rfl
    unfold Invocation.referenceCountMulti at hb ⊢
    rcases hb with hle | him
    · have hle' : s.heap.edgeCount e.1 + s.multiplicity e.1 ≤ e0.refcnt := hle
      left
      rw [hedge, hrefcnt, hmult]
      omega
    · right
      rw [himm]
      exact him

/-- A successful fresh-key known-hash insert preserves multiplicity safety. -/
theorem knownHashSetItem_contract_multiSafe {S : Singletons} {E : Env}
    {s t : Invocation} {r : ApiResult} {out : List Arg}
    {d k v : ObjId} {h : Int} {es es' : List (ObjId × ObjId)} {c : HeapObject}
    (hs : Invocation.MultiSafe S s)
    (hd : s.heap.lookup d = some c) (hc : c.obj = .dict es)
    (hfind : List.replaceKey es k v = (es', none))
    (hpre : (dictSetItemKnownHash E).pre s
      [.obj (some d), .obj (some k), .obj (some v), .num h])
    (hfresh : s.heap.findKeyEqualB es k = none)
    (hpost : (dictSetItemKnownHash E).postOk s
      [.obj (some d), .obj (some k), .obj (some v), .num h] r out t) :
    Invocation.MultiSafe S t := by
  have hs' := Invocation.safeOfMultiSafeDedup hs
  obtain ⟨hnodup, hdistinct⟩ := dictInsert_facts (S := S) hs' hd hc hfind hfresh
  dsimp [dictSetItemKnownHash] at hpre hpost
  obtain ⟨-, -, hk, hv, -⟩ := hpre
  obtain ⟨-, ht⟩ := hpost
  unfold DictSetPost at ht
  have hups : s.dictUpsert d k v = s.dictInsert d k v := by
    unfold Invocation.dictUpsert
    rw [hd]
    simp [hc, hfresh]
  rw [hups] at ht
  subst ht
  exact dictInsert_multiSafe hs hd hc hk hv hnodup hdistinct

/-- Raising an exception whose references are live preserves multiplicity safety. -/
private theorem raise_multiSafe {S : Singletons} {s : Invocation} {e : PyErr}
    (hs : Invocation.MultiSafe S s)
    (hlive : ∀ o, o ∈ e.value.toList ++ e.traceback.toList → s.heap.live o = true) :
    Invocation.MultiSafe S (s.raise e) := by
  rcases hs with ⟨hwf, _, hown, hbor, hbound⟩
  refine ⟨hwf, ?_, hown, hbor, hbound⟩
  unfold Invocation.raise Invocation.exceptionRefsLive
  cases hv : e.value with
  | none =>
      simp only [Option.toList, List.nil_append] at hlive
      cases ht : e.traceback with
      | none => simp [hv, ht]
      | some t =>
          simp only [hv, ht] at hlive ⊢
          exact ⟨trivial, hlive t (by simp [hv, ht])⟩
  | some v =>
      cases ht : e.traceback with
      | none =>
          simp only [hv, ht] at hlive ⊢
          exact ⟨hlive v (by simp [hv, ht]), trivial⟩
      | some t =>
          simp only [hv, ht] at hlive ⊢
          exact ⟨hlive v (by simp [hv, ht]), hlive t (by simp [hv, ht])⟩

/-- The known-hash failure path preserves multiplicity safety. -/
theorem knownHash_err_multiSafe {S : Singletons} {E : Env} {s t : Invocation}
    {d k v : ObjId} {h : Int} {r : ApiResult} {out : List Arg} {e : PyErr}
    (hs : Invocation.MultiSafe S s)
    (hpost : (dictSetItemKnownHash E).postErr s
      [.obj (some d), .obj (some k), .obj (some v), .num h] r out e t) :
    r = .int (-1) ∧ t.heap = s.heap ∧ t.owned = s.owned ∧ t.borrowed = s.borrowed ∧
      Invocation.MultiSafe S t := by
  unfold dictSetItemKnownHash at hpost
  obtain ⟨hr, -, he, ht⟩ := hpost
  refine ⟨hr, ?_, ?_, ?_, ?_⟩
  · rw [ht]; rfl
  · rw [ht]; rfl
  · rw [ht]; rfl
  · rw [ht]
    exact raise_multiSafe hs (by intro o ho; simp [he] at ho)

private theorem list_mem_removeFirst_owned_of_ne {l : List ObjId} {k v : ObjId}
    (hv : v ∈ l) (hne : v ≠ k) : v ∈ l.removeFirstOwned k := by
  induction l with
  | nil => cases hv
  | cons a rest ih =>
      simp only [List.removeFirstOwned]
      by_cases hk : a = k
      · rw [if_pos hk]
        rcases List.mem_cons.mp hv with h | h
        · exact absurd (h.trans hk) hne
        · exact h
      · rw [if_neg hk]
        rcases List.mem_cons.mp hv with h | h
        · exact List.mem_cons.mpr (Or.inl h)
        · exact List.mem_cons.mpr (Or.inr (ih h))

/-- One successful fresh-key pair under multiplicity ownership: the known-hash
insert preserves `MultiSafe`, and each `decRefOne` discharges exactly one owned
occurrence of the key or value. -/
theorem dictSource_pair_success_multiSafe {S : Singletons} {E : Env}
    {s t u v : Invocation} {d k val : ObjId} {h : Int}
    {es es' : List (ObjId × ObjId)} {c : HeapObject}
    {rK rK' rV : ApiResult} {outK outV : List Arg}
    (hs : Invocation.MultiSafe S s)
    (hd : s.heap.lookup d = some c) (hc : c.obj = .dict es)
    (hfind : List.replaceKey es k val = (es', none))
    (hpre : (dictSetItemKnownHash E).pre s
      [.obj (some d), .obj (some k), .obj (some val), .num h])
    (hfresh : s.heap.findKeyEqualB es k = none)
    (hpostK : (dictSetItemKnownHash E).postOk s
      [.obj (some d), .obj (some k), .obj (some val), .num h] rK outK t)
    (hkeyOwn : k ∈ t.owned) (hvalOwn : val ∈ t.owned) (hne : k ≠ val)
    (hkeyErr : k ∉ t.errRefs) (hvalErr : val ∉ t.errRefs)
    (hpostKey : (decRefOne E).postOk t [.obj (some k)] rK' outK u)
    (hpostVal : (decRefOne E).postOk u [.obj (some val)] rV outV v) :
    Invocation.MultiSafe S v ∧ u = t.releaseOne k ∧ v = u.releaseOne val ∧
      v.owned.occurs k = t.owned.occurs k - 1 ∧
      v.owned.occurs val = t.owned.occurs val - 1 := by
  have hT : Invocation.MultiSafe S t :=
    knownHashSetItem_contract_multiSafe hs hd hc hfind hpre hfresh hpostK
  have hkrel := decRefOne_post_multiSafe (S := S) (E := E) (s := t) (o := k)
    hT ⟨hkeyOwn, hkeyErr⟩ hpostKey
  obtain ⟨hU, huEq, hkOcc⟩ := hkrel
  have hvalU : val ∈ u.owned := by
    rw [huEq]
    exact list_mem_removeFirst_owned_of_ne hvalOwn (Ne.symm hne)
  have hvalErrU : val ∉ u.errRefs := by
    rw [huEq]
    simpa [Invocation.releaseOne, Invocation.errRefs] using hvalErr
  have hvrel := decRefOne_post_multiSafe (S := S) (E := E) (s := u) (o := val)
    hU ⟨hvalU, hvalErrU⟩ hpostVal
  obtain ⟨hV, hvEq, hvalOcc⟩ := hvrel
  refine ⟨hV, huEq, hvEq, ?_, ?_⟩
  · rw [hvEq]
    change (u.owned.removeFirstOwned val).occurs k = t.owned.occurs k - 1
    rw [List.occurs_removeFirstOwned_of_ne (l := u.owned) (o := val) (x := k) hne]
    rw [hkOcc]
  · have hUnchanged : u.owned.occurs val = t.owned.occurs val := by
      rw [huEq]
      exact List.occurs_removeFirstOwned_of_ne (l := t.owned) (o := k) (x := val) (Ne.symm hne)
    have hvOcc : (u.owned.removeFirstOwned val).occurs val =
        u.owned.occurs val - 1 :=
      List.occurs_removeFirstOwned (l := u.owned) (o := val) hvalU
    rw [hvEq]
    change (u.owned.removeFirstOwned val).occurs val = t.owned.occurs val - 1
    rw [hvOcc, hUnchanged]

/-- A failed known-hash pair under multiplicity ownership drops exactly one
dict occurrence while keeping the current and remaining slots owned. -/
theorem dictSource_pair_failure_multiSafe {S : Singletons} {E : Env}
    {s t : Invocation} {d k val : ObjId} {h : Int}
    {r : ApiResult} {out : List Arg} {e : PyErr}
    (hs : Invocation.MultiSafe S s)
    (hpost : (dictSetItemKnownHash E).postErr s
      [.obj (some d), .obj (some k), .obj (some val), .num h] r out e t)
    (hdictOwn : d ∈ s.owned)
    (hkeyOwn : k ∈ s.owned) (hvalOwn : val ∈ s.owned)
    (hkeyNe : k ≠ d) (hvalNe : val ≠ d) :
    Invocation.MultiSafe S (t.releaseOne d) ∧
      (t.releaseOne d).owned.occurs d = s.owned.occurs d - 1 ∧
      k ∈ (t.releaseOne d).owned ∧ val ∈ (t.releaseOne d).owned := by
  have hTp := knownHash_err_multiSafe hs hpost
  obtain ⟨-, hheap, hown, hbor, hT⟩ := hTp
  unfold dictSetItemKnownHash at hpost
  obtain ⟨-, -, he, ht⟩ := hpost
  have hdT : d ∈ t.owned := by rw [hown]; exact hdictOwn
  have hdErr : d ∉ t.errRefs := by
    rw [ht]
    simp [Invocation.errRefs, Invocation.raise, he]
  have hrel := Invocation.releaseOne_multiSafe (S := S) (s := t) (o := d) hT hdT hdErr
  have hoccT : (t.releaseOne d).owned.occurs d = t.owned.occurs d - 1 := by
    have h := Invocation.multiplicity_releaseOne (s := t) (o := d) hdT
    simpa [Invocation.multiplicity, List.occurs] using h
  refine ⟨hrel, ?_, ?_, ?_⟩
  · rw [hoccT, hown]
  · show k ∈ List.removeFirstOwned t.owned d
    rw [hown]
    exact list_mem_removeFirst_owned_of_ne hkeyOwn hkeyNe
  · show val ∈ List.removeFirstOwned t.owned d
    rw [hown]
    exact list_mem_removeFirst_owned_of_ne hvalOwn hvalNe

theorem witness_dictInsert_multiSafe_duplicate :
    let s : Invocation := (sampleInvocation.acquire 1).acquire 1
    Invocation.MultiSafe sampleSingletons s ∧
      Invocation.MultiSafe sampleSingletons (s.dictInsert 7 3 6) := by
  let s : Invocation := (sampleInvocation.acquire 1).acquire 1
  have hsafe : Invocation.Safe sampleSingletons sampleInvocation := by decide
  have hmulti : Invocation.MultiSafe sampleSingletons sampleInvocation := hsafe.toMultiSafe
  have hlive : sampleInvocation.heap.live 1 = true := by decide
  have hdup : Invocation.MultiSafe sampleSingletons s :=
    Invocation.acquire_duplicate_multiSafe hmulti hlive
  refine ⟨hdup, ?_⟩
  have hd : s.heap.lookup 7 = some
      ({ obj := .dict [(4, 6), (5, 6)], refcnt := 1, immortal := false } :
        HeapObject) := by
    simp [s, sampleInvocation, sampleHeap, Invocation.acquire, Heap.incRef,
      Heap.modify, Heap.lookup]
  have hk : s.heap.live 3 = true := by decide
  have hv : s.heap.live 6 = true := by decide
  have hkeys : (([(4, 6), (5, 6)] ++ [(3, 6)]).map Prod.fst).Nodup := by decide
  have hdistinct : s.heap.keysDistinct ([(4, 6), (5, 6)] ++ [(3, 6)]) = true := by decide
  exact dictInsert_multiSafe (S := sampleSingletons) (s := s)
    (d := 7) (k := 3) (v := 6) hdup hd rfl hk hv hkeys hdistinct

/-! Residual wall: duplicate-key replacement under multiplicity ownership is
left to a `MultiSafe`-aware `Heap.dictReplace` bound proof; it remains recorded
in `R4cChecks` rather than asserted by a vacuous theorem. -/

end Zigolean.MemoryBridge
