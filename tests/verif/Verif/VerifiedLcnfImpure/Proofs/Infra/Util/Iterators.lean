module

public import Std.Data.Iterators.Lemmas

/-!
`IterM.zip` of two array iterators, mapped with `IterM.mapM` and collected with `IterM.toArray`,
is `Array.mapM` over `Array.zip`.
-/

@[expose] public section

open Std Std.Iterators

theorem attach_bind_val
    {m : Type → Type} [Monad m] [MonadAttach m] [LawfulMonad m] [WeaklyLawfulMonadAttach m]
    {α β : Type} (x : m α) (g : α → m β)
    : (MonadAttach.attach x >>= fun a => g a.val) = x >>= g := by
  conv => rhs; rw [← WeaklyLawfulMonadAttach.map_attach (x := x)]
  simp

theorem toArray_mapM_zip_iterFromIdxM
    {m : Type → Type} [Monad m] [MonadAttach m] [LawfulMonad m] [WeaklyLawfulMonadAttach m]
    {α β γ : Type} (xs : Array α) (ys : Array β) (f : α × β → m γ)
    (pos : Nat)
    : ((IterM.Intermediate.zip (xs.iterFromIdxM m pos) none (ys.iterFromIdxM m pos)).mapM f).toArray
      = ((xs.toList.drop pos).zip (ys.toList.drop pos)).toArray.mapM f := by
  induction h : xs.size - pos generalizing pos with
  | zero =>
    rw [IterM.toArray_eq_match_step, IterM.step_mapM, IterM.step_intermediateZip,
      Array.step_iterFromIdxM]
    have : ¬ pos < xs.size := by omega
    simp [this, List.drop_eq_nil_of_le (by simp; omega : xs.toList.length ≤ pos)]
  | succ n ih =>
    have hlt : pos < xs.size := by omega
    rw [IterM.toArray_eq_match_step, IterM.step_mapM, IterM.step_intermediateZip,
      Array.step_iterFromIdxM]
    simp [hlt]
    rw [IterM.toArray_eq_match_step, IterM.step_mapM, IterM.step_intermediateZip,
      Array.step_iterFromIdxM (array := ys)]
    by_cases hb : pos < ys.size
    · simp [hb, ih (pos + 1) (by omega), List.drop_eq_getElem_cons hlt,
        List.drop_eq_getElem_cons hb]
      exact attach_bind_val _ (fun a => (fun a_1 => (a :: a_1).toArray) <$> _)
    · simp [hb, List.drop_eq_nil_of_le (by simp; omega : ys.toList.length ≤ pos)]

theorem toArray_mapM_zip_iterM
    {m : Type → Type} [Monad m] [MonadAttach m] [LawfulMonad m] [WeaklyLawfulMonadAttach m]
    {α β γ : Type} (xs : Array α) (ys : Array β) (f : α × β → m γ)
    : ((xs.iterM m).zip (ys.iterM m) |>.mapM f |>.toArray) = (xs.zip ys).mapM f := by
  simp_all [IterM.zip_eq_intermediateZip, Array.iterM_eq_iterFromIdxM,
    toArray_mapM_zip_iterFromIdxM, Array.mapM_eq_mapM_toList]
