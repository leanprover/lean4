module

public import Lean.Compiler.LCNF.Basic
public import Std.WP
public import Std.Data.HashMap.Lemmas
import all Lean.Compiler.LCNF.Basic

/-!
Invariant rules for `forM`, `forIn` and `anyM` loops over lists, arrays, hash maps, ranges and the
subterms of `Code` (`Code.forM`), in any monad with a `Std.WP` interpretation, and for
`DeclValue.forCodeM`.
-/

@[expose] public section

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF

variable
  {m : Type → Type u} [Monad m]
  {Pred : Type w} {EPosts : Type w'}
  [PartialOrder Pred] [PartialOrder EPosts] [MonadicWP m Pred EPosts] [MonadicWP.IsLaxDistrib m]

theorem List.forM_inv
    {α : Type} (l : List α) (f : α → m PUnit)
    (I : Pred) (E : EPosts) (hf : ∀ a ∈ l, Triple (f a) I (fun _ => I) E)
    : Triple (l.forM f) I (fun _ => I) E := by
  induction l with
  | nil => exact Triple.pure _ PartialOrder.rel_refl
  | cons a l ih =>
    exact
      Triple.bind _ _ (fun _ => I) (hf a (by simp)) (fun _ => ih fun b hb => hf b (by simp [hb]))

theorem Array.forM_inv
    {α : Type} (xs : Array α) (f : α → m PUnit)
    (I : Pred) (E : EPosts) (hf : ∀ a ∈ xs, Triple (f a) I (fun _ => I) E)
    : Triple (xs.forM f) I (fun _ => I) E := by
  rcases xs with ⟨l⟩
  rw [List.forM_toArray' l _ rfl]
  exact List.forM_inv l f I E fun a ha => hf a (by simpa using ha)

/-- `Code.forM c f` preserves every invariant that `f` preserves. -/
theorem Code.forM_inv
    {pu : Purity} (f : Code pu → m Unit)
    (I : Pred) (E : EPosts) (hf : ∀ c, Triple (f c) I (fun _ => I) E)
    (c : Code pu)
    : Triple (c.forM f) I (fun _ => I) E := by
  rw [Code.forM]
  induction c using Code.forM.go.induct with
  | _ c ih =>
    rw [Code.forM.go.eq_def]
    refine Triple.bind _ _ (fun _ => I) (hf c) fun _ => ?_
    cases c <;> dsimp only at ih ⊢
      <;> first
        | exact ih
        | exact Triple.bind _ _ (fun _ => I) ih.1 fun _ => ih.2
        | exact Array.forM_inv _ _ I E ih
        | exact Triple.pure _ PartialOrder.rel_refl

theorem DeclValue.forCodeM_inv
    {pu : Purity} (f : Code pu → m Unit)
    (I : Pred) (E : EPosts) (hf : ∀ c, Triple (f c) I (fun _ => I) E)
    (v : DeclValue pu)
    : Triple (v.forCodeM f) I (fun _ => I) E := by
  cases v
  · exact hf _
  · exact Triple.pure _ PartialOrder.rel_refl

theorem List.forIn'_inv
    {α β : Type} (l : List α) (f : (a : α) → a ∈ l → β → m (ForInStep β))
    (I : Pred) (E : EPosts) (hf : ∀ a (h : a ∈ l) b, Triple (f a h b) I (fun _ => I) E)
    (b : β)
    : Triple (forIn' l b f) I (fun _ => I) E :=
  Spec.forIn'_list_const_inv
    (inv := fun _ => I)
    fun a h b =>
      ⟨PartialOrder.rel_trans (hf a h b).le_wp
        (WP.wp_mono_post fun r => by cases r <;> exact PartialOrder.rel_refl)⟩

theorem List.forIn_inv
    {α β : Type} (l : List α) (f : α → β → m (ForInStep β))
    (I : Pred) (E : EPosts) (hf : ∀ a ∈ l, ∀ b, Triple (f a b) I (fun _ => I) E)
    (b : β)
    : Triple (forIn l b f) I (fun _ => I) E :=
  Spec.forIn_list
    (inv := fun _ _ _ => I)
    fun _ cur _ h b =>
      ⟨PartialOrder.rel_trans (hf cur (by simp [h]) b).le_wp
        (WP.wp_mono_post fun r => by cases r <;> exact PartialOrder.rel_refl)⟩

theorem Array.forIn_inv
    {α β : Type} (xs : Array α) (f : α → β → m (ForInStep β))
    (I : Pred) (E : EPosts) (hf : ∀ a ∈ xs, ∀ b, Triple (f a b) I (fun _ => I) E)
    (b : β)
    : Triple (forIn xs b f) I (fun _ => I) E := by
  rw [← Array.forIn_toList]
  exact List.forIn_inv xs.toList f I E (fun a h => hf a (Array.mem_toList_iff.1 h)) b

theorem HashMap.forIn_inv
    [LawfulMonad m]
    {α β γ : Type} [BEq α] [Hashable α]
    (M : Std.HashMap α β) (f : α × β → γ → m (ForInStep γ)) (I : Pred) (E : EPosts)
    (hf : ∀ a ∈ M.toList, ∀ b, Triple (f a b) I (fun _ => I) E)
    (b : γ)
    : Triple (forIn M b f) I (fun _ => I) E := by
  grind [Std.HashMap.forIn_eq_forIn_toList, List.forIn_inv]

theorem Rco.forIn'_inv
    [LawfulMonad m]
    {β : Type} (n : Nat) (f : (i : Nat) → i ∈ (0...n) → β → m (ForInStep β))
    (I : Pred) (E : EPosts) (hf : ∀ i (h : i ∈ (0...n)) b, Triple (f i h b) I (fun _ => I) E)
    (b : β)
    : Triple (forIn' (0...n) b f) I (fun _ => I) E := by
  rw [Std.Rco.forIn'_eq_forIn'_toList]
  exact List.forIn'_inv _ _ I E (fun i h b => hf i _ b) b

theorem List.anyM_inv
    {α : Type} (l : List α) (f : α → m Bool)
    (I : Pred) (E : EPosts) (hf : ∀ a ∈ l, Triple (f a) I (fun _ => I) E)
    : Triple (l.anyM f) I (fun _ => I) E := by
  induction l with
  | nil => rw [List.anyM_nil]; exact Triple.pure _ PartialOrder.rel_refl
  | cons a l ih =>
    rw [List.anyM_cons]
    exact Triple.bind _ _ (fun _ => I) (hf a (by simp)) fun b => by grind [Triple.pure]

end Lean.Compiler.LCNF
