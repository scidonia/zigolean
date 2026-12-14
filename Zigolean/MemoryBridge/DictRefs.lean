/-
The source-level private-dict ownership boundary in the Python builder.

`zigolean_dom.zig` `newDictFromRefs` allocates with `PyDict_New` for an empty
pair list and `_PyDict_NewPresized` otherwise, inserts each pair with
`_PyDict_SetItem_KnownHash`, and then drops its own key and value references
with `Py_DecRef`.  On a failed insert it drops the dict instead and leaves the
current and remaining caller slots populated.  This module states those
source-call effects against C2/C3/C4/C7: one successful pair transfer under a
fresh unique key, one failed pair with its dict cleanup, and the presized
allocation.  The loop itself is a list recursion over these steps.  Duplicate
key replacement, the `PyObject_Hash` failure path, and the pair-loop
composition theorem are not modelled here and remain open.

The C2 ownership set is a set of identities.  The shipped builder can hold two
independent owned references to the same cached key/singleton, which a single
set cannot represent; that limitation is recorded as a statement wall in
`Zigolean.MemoryBridge.Register`, not hidden by a weakened ownership predicate.
-/
import Zigolean.CPython.Private
import Zigolean.CPython.Api

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zigolean.MemoryBridge

open LeanLLVM.JSON
open Zigolean.CPython

theorem List.mem_removeId_of_ne {l : List ObjId} {o x : ObjId}
    (hx : x ∈ l) (hne : x ≠ o) : x ∈ List.removeId l o := by
  unfold List.removeId
  exact List.mem_filter.mpr ⟨hx, by simp [hne]⟩

theorem List.not_mem_removeId_of_not_mem {l : List ObjId} {o x : ObjId}
    (hx : x ∉ l) : x ∉ List.removeId l o := by
  intro h
  exact hx (List.mem_filter.mp h).1

/-- `_PyDict_NewPresized` produces a fresh owned empty dict and preserves the
invocation invariant (C4's `dictNewPresized_ok`). -/
theorem dictSource_create_safe {S : Singletons} {E : Env} {s t : Invocation}
    {m : Int} {r : ApiResult} {out : List Arg}
    (hsafe : Invocation.Safe S s)
    (hpost : (dictNewPresized E).postOk s [.num m] r out t) :
    ∃ d : ObjId, r = .newRef d ∧ CellIs t d (.dict []) ∧
      t.owned = d :: s.owned ∧ t.borrowed = s.borrowed ∧ Invocation.Safe S t := by
  obtain ⟨d, hr, hcell, huniq, hown, hbor, hsafeT⟩ :=
    dictNewPresized_ok (S := S) hsafe hpost
  exact ⟨d, hr, hcell, hown, hbor, hsafeT⟩

/-- One successful `newDictFromRefs` pair: the private known-hash insert leaves
the reference sets alone, then the source drops the key and value temporaries.
The two `Py_DecRef` calls are C2 releases; the result is safe and both
temporaries are gone, so the caller's slot-clearing must not release them
again. -/
theorem dictSource_pair_success {S : Singletons} {E : Env}
    {s t u v : Invocation} {d k val : ObjId} {h : Int}
    {es es' : List (ObjId × ObjId)} {c : HeapObject}
    {rK rK' rV : ApiResult} {outK outV : List Arg}
    (hsafe : Invocation.Safe S s)
    (hd : s.heap.lookup d = some c) (hc : c.obj = .dict es)
    (hfind : List.replaceKey es k val = (es', none))
    (hpre : (dictSetItemKnownHash E).pre s
      [.obj (some d), .obj (some k), .obj (some val), .num h])
    (hfresh : s.heap.findKeyEqualB es k = none)
    (hpostK : (dictSetItemKnownHash E).postOk s
      [.obj (some d), .obj (some k), .obj (some val), .num h] rK outK t)
    (hkeyOwn : k ∈ t.owned) (hvalOwn : val ∈ t.owned) (hne : k ≠ val)
    (hkeyErr : k ∉ t.errRefs) (hvalErr : val ∉ t.errRefs)
    (hpostKey : (decRef E).postOk t [.obj (some k)] rK' outK u)
    (hpostVal : (decRef E).postOk u [.obj (some val)] rV outV v) :
    Invocation.Safe S v ∧ k ∉ v.owned ∧ val ∉ v.owned := by
  have hsafeT := knownHashSetItem_contract_safe
    (a := [.obj (some d), .obj (some k), .obj (some val), .num h])
    (r := rK) (out := outK) hsafe hd hc hfind hpre hfresh hpostK
  unfold decRef at hpostKey hpostVal
  obtain ⟨-, htKey⟩ := hpostKey
  obtain ⟨-, htVal⟩ := hpostVal
  have hsafeU : Invocation.Safe S u := by
    rw [htKey]
    exact release_wellFormed hsafeT hkeyOwn hkeyErr
  have hvalU : val ∈ u.owned := by
    rw [htKey]
    exact List.mem_removeId_of_ne hvalOwn (Ne.symm hne)
  have hvalErrU : val ∉ u.errRefs := by
    rw [htKey]
    change val ∉ t.errRefs
    exact hvalErr
  have hsafeV : Invocation.Safe S v := by
    rw [htVal]
    exact release_wellFormed hsafeU hvalU hvalErrU
  have hkeyNotU : k ∉ u.owned := by
    rw [htKey]
    exact List.not_mem_removeId t.owned k
  refine ⟨hsafeV, ?_, ?_⟩
  · rw [htVal]
    exact List.not_mem_removeId_of_not_mem hkeyNotU
  · rw [htVal]
    exact List.not_mem_removeId u.owned val

/-- One failed `_PyDict_SetItem_KnownHash` pair: the failure touches no
reference set, the source drops the newly created dict, and the key/value
temporaries remain owned for the caller's unwind.  The dict is not released
twice: it ends absent from `owned`. -/
theorem dictSource_pair_failure {S : Singletons} {E : Env}
    {s t u : Invocation} {d k val : ObjId} {h : Int}
    {r : ApiResult} {out : List Arg} {e : PyErr}
    (hsafe : Invocation.Safe S s)
    (hpostK : (dictSetItemKnownHash E).postErr s
      [.obj (some d), .obj (some k), .obj (some val), .num h] r out e t)
    (hdictOwn : d ∈ s.owned) (hdictErrT : d ∉ t.errRefs)
    (hkeyOwn : k ∈ s.owned) (hvalOwn : val ∈ s.owned)
    (hkeyNe : k ≠ d) (hvalNe : val ≠ d) :
    Invocation.Safe S (t.release d) ∧ d ∉ (t.release d).owned ∧
      k ∈ (t.release d).owned ∧ val ∈ (t.release d).owned := by
  have herr := knownHash_err_safe (S := S) hsafe hpostK
  obtain ⟨hr, hheap, hown, hbor, hsafeT⟩ := herr
  have hsafeU : Invocation.Safe S (t.release d) := by
    exact release_wellFormed hsafeT (by rw [hown]; exact hdictOwn) hdictErrT
  refine ⟨hsafeU, ?_, ?_, ?_⟩
  · exact List.not_mem_removeId t.owned d
  · exact List.mem_removeId_of_ne (by rw [hown]; exact hkeyOwn) hkeyNe
  · exact List.mem_removeId_of_ne (by rw [hown]; exact hvalOwn) hvalNe

/-- The source's `Py_DecRef` on the dict after a failed insert is the same C2
release as `sinkRelease`; the cleanup theorem is named here for the builder
call site. -/
theorem dictSource_dict_release_safe {S : Singletons} {s : Invocation} {d : ObjId}
    (hsafe : Invocation.Safe S s) (hown : d ∈ s.owned) (herr : d ∉ s.errRefs) :
    Invocation.Safe S (s.release d) ∧ d ∉ (s.release d).owned :=
  ⟨release_wellFormed hsafe hown herr, List.not_mem_removeId s.owned d⟩

end Zigolean.MemoryBridge
