module

public import Init.Data.Array.QSort.Basic
public import Init.Data.Vector.Perm
import all Init.Data.Array.QSort.Basic

/-! `Array.qsort` permutes its input. -/

namespace Lean.Compiler.LCNF.ExplicitRcModel

theorem qpartition_loop_perm
    {α : Type} {n : Nat} (lt : α → α → Bool)
    (lo hi : Nat) (hhi : hi < n)
    (pivot : α) (as : Vector α n)
    (i k : Nat) (ilo : lo ≤ i) (ik : i ≤ k) (w : k ≤ hi)
    : (Array.qpartition.loop lt lo hi hhi pivot as i k ilo ik w).2.Perm as := by
  induction as, i, k, ilo, ik, w using Array.qpartition.loop.induct lt lo hi hhi pivot with
  | case1 as i k ilo ik w h hlt ih =>
    rw [Array.qpartition.loop, dite_eq_left h, ite_eq_left hlt]
    exact ih.trans (Vector.swap_perm _ _)
  | case2 as i k ilo ik w h hlt ih =>
    rw [Array.qpartition.loop, dite_eq_left h, ite_eq_right hlt]
    exact ih
  | case3 as i k ilo ik w h =>
    rw [Array.qpartition.loop, dite_eq_right h]
    exact Vector.swap_perm (by omega) hhi

theorem ite_swap_perm
    {α : Type} {n : Nat} (c : Bool) (x : Vector α n) (i j : Nat) (hi : i < n) (hj : j < n)
    : (if c = true then x.swap i j hi hj else x).Perm x := by
  grind [Vector.swap_perm, Vector.Perm.refl]

theorem qpartition_perm
    {α : Type} {n : Nat} (as : Vector α n) (lt : α → α → Bool)
    (lo hi : Nat) (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n)
    : (Array.qpartition as lt lo hi w hlo hhi).2.Perm as := by
  unfold Array.qpartition
  dsimp only
  exact (qpartition_loop_perm _ _ _ _ _ _ _ _ _ _ _).trans
    ((ite_swap_perm _ _ _ _ _ _).trans
      ((ite_swap_perm _ _ _ _ _ _).trans (ite_swap_perm _ _ _ _ _ _)))

theorem qsort_sort_perm
    {α : Type} (lt : α → α → Bool)
    {n : Nat} (as : Vector α n)
    (lo hi : Nat) (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n)
    : (Array.qsort.sort lt as lo hi w hlo hhi).Perm as := by
  induction as, lo, hi, w, hlo, hhi using Array.qsort.sort.induct lt with
  | case1 as lo hi w hlo hhi h mid hmid as' hq hge =>
    rw [Array.qsort.sort, dite_eq_left h]
    simp only [hq, dite_eq_left hge]
    have := qpartition_perm as lt lo hi w hlo hhi
    rw [hq] at this
    exact this
  | case2 as lo hi w hlo hhi h mid hmid as' hq hge ih1 ih2 =>
    rw [Array.qsort.sort, dite_eq_left h]
    simp only [hq, dite_eq_right hge]
    have := qpartition_perm as lt lo hi w hlo hhi
    rw [hq] at this
    exact ih2.trans (ih1.trans this)
  | case3 as lo hi w hlo hhi h => rw [Array.qsort.sort, dite_eq_right h]

theorem qsort_perm {α : Type} (as : Array α) (lt : α → α → Bool)
    : (as.qsort lt).toList.Perm as.toList := by
  unfold Array.qsort
  dsimp only
  split
  · exact List.Perm.refl _
  · rename_i hs
    refine (Vector.perm_iff_toList_perm.1 (qsort_sort_perm lt as.toVector _ _ ?_ ?_ ?_)).trans ?_
    all_goals first | omega | simp

end Lean.Compiler.LCNF.ExplicitRcModel
