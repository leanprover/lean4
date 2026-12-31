module
import all Lean.Data.NameMap.Basic
import all Verif.Lean.Meta.DiscrTree.Merge
import Std.Data.TreeSet.Lemmas

/-! Check membership and iteration order for the union of two name sets. -/

open Lean Std

local instance : LawfulEqCmp Name.quickCmp where
  eq_of_compare {a b} h :=
    DiscrTreeMergeSpec.Name.eq_of_not_quickLt
      (by simp [Name.quickLt, h])
      (by simp [Name.quickLt, OrientedCmp.eq_swap (a := b) (b := a), h])

theorem Lean.NameSet.append_toList (s t : TreeSet Name Name.quickCmp) :
    TreeSet.toList (NameSet.append s t) = (s ∪ t).toList := by
  apply TreeSet.Equiv.toList_eq
  apply TreeSet.Equiv.of_forall_mem_iff
  intro n
  change n ∈ t.foldl (init := s) (fun s n => s.insert n) ↔ n ∈ s ∪ t
  rw [TreeSet.mem_union_iff, TreeSet.foldl_eq_foldl_toList,
    ← TreeSet.mem_toList (t := t)]
  generalize t.toList = l
  induction l generalizing s with
  | nil => simp
  | cons k ks ih =>
    simp only [List.foldl_cons, ih, TreeSet.mem_insert, LawfulEqCmp.compare_eq_iff_eq, List.mem_cons]
    grind
