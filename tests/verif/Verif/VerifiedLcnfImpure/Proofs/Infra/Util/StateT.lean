module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CompilerM

/-! Facts about passes with local state, i.e. programs in `StateT σ CompilerM`. -/

@[expose] public section

set_option experimental.vcgen true

open Std.WP Lean.Order

/-- A loop that only modifies the state is a fold over the state. -/
theorem Array.forM_modify_StateT
    {σ α : Type} {m : Type → Type} [Monad m] [LawfulMonad m] (xs : Array α) (g : σ → α → σ)
    : xs.forM (fun a => (_root_.modify fun s => g s a : StateT σ m PUnit))
      = _root_.modify fun s => xs.foldl g s := by
  rcases xs with ⟨l⟩
  rw [List.forM_toArray' l _ rfl]
  simp only [List.foldl_toArray]
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.forM, ih]
    apply StateT.ext
    intro s
    simp

/--
Maps `g` over a list from left to right, threading the second component of its results. This is
the pure counterpart of `List.mapM` in a state monad.
-/
def List.mapThread {α β τ : Type} (g : α → τ → β × τ) : List α → τ → List β × τ
  | [], t => ([], t)
  | x :: xs, t =>
    let a := g x t
    let r := List.mapThread g xs a.2
    (a.1 :: r.1, r.2)

namespace Lean.Compiler.LCNF

@[spec]
theorem forM_modify_StateT_spec
    {σ α : Type} (xs : Array α) (g : σ → α → σ)
    {post : PUnit → σ → CompilerM.Assn} {epost : Exception → Prop}
    : ⦃fun s => post ⟨⟩ (xs.foldl g s)⦄
      xs.forM (fun a => (modify fun s => g s a : StateT σ CompilerM PUnit))
      ⦃post; epost⦄ := by
  rw [Array.forM_modify_StateT]
  vcgen with finish

namespace StateTCompilerM

theorem wp_apply
    {σ α : Type} (x : StateT σ CompilerM α) (post : α → σ → CompilerM.Assn)
    (epost : Exception → Prop) (s : σ) (ctx : CompilerM.Context) (st : CompilerM.State)
    : wp x post epost s ctx st
      ↔ match x s ctx st with
        | .ok ((a, s'), st') => post a s' ctx st'
        | .error e => epost e := by
  rw [StateT.wp_apply_eq, CompilerM.wp_apply]
  simp only [StateT.run]
  split <;> simp_all

theorem triple_iff
    {σ α : Type} {x : StateT σ CompilerM α} {P : σ → CompilerM.Assn} {Q : α → σ → CompilerM.Assn}
    {E : Exception → Prop}
    : ⦃P⦄ x ⦃Q; E⦄
      ↔ ∀ s ctx st,
        P s ctx st
          → match x s ctx st with
            | .ok ((a, s'), st') => Q a s' ctx st'
            | .error e => E e := by
  rw [Triple.iff]
  exact forall_congr' fun s =>
    forall_congr' fun ctx => forall_congr' fun st => imp_congr_right fun _ => wp_apply ..

/-- Running a local-state program from the state `s`. -/
theorem run'_of_triple
    {σ α : Type} {x : StateT σ CompilerM α} {P : σ → CompilerM.Assn} {Q : α → σ → CompilerM.Assn}
    {E : Exception → Prop} (h : ⦃P⦄ x ⦃Q; E⦄) (s : σ)
    {P' : CompilerM.Assn} {Q' : α → CompilerM.Assn}
    (hP : ∀ ctx st, P' ctx st → P s ctx st) (hQ : ∀ a s' ctx st, Q a s' ctx st → Q' a ctx st)
    : ⦃P'⦄ x.run' s ⦃Q'; E⦄ := by
  rw [CompilerM.triple_iff]
  intro ctx st hP'
  have := triple_iff.1 h s ctx st (hP ctx st hP')
  simp only [StateT.run']
  show match (x s ctx st).map (fun (p : (α × σ) × CompilerM.State) => (p.1.1, p.2)) with
    | .ok (a, s') => Q' a ctx s'
    | .error e => E e
  split at this <;> simp_all [Except.map]
  exact hQ _ _ _ _ this

/-- A triple for a local-state program gives a triple for running it from the state `s₀`. -/
theorem run_triple
    {σ α : Type} (x : StateT σ CompilerM α) (s₀ : σ)
    {P : σ → CompilerM.Assn} {Q : α → σ → CompilerM.Assn} {E : Exception → Prop} (h : ⦃P⦄ x ⦃Q; E⦄)
    : ⦃P s₀⦄ x.run s₀ ⦃fun p => Q p.1 p.2; E⦄ := by
  rw [Triple.iff] at h ⊢
  have := h s₀
  rwa [StateT.wp_apply_eq] at this

end StateTCompilerM

/--
`List.mapM` in `StateT σ CompilerM` computes `List.mapThread g` when each step computes `g`, with
the local state and the state of `CompilerM` related to the pure one by `R`.
-/
theorem List.mapM_StateT_spec
    {σ τ α β : Type} (R : σ → τ → CompilerM.State → Prop) (g : α → τ → β × τ)
    (f : α → StateT σ CompilerM β) (xs : List α)
    (hf
      : ∀ x ∈ xs, ∀ t, ⦃fun s _ c => R s t c⦄ f x ⦃fun r s _ c => r = (g x t).1 ∧ R s (g x t).2 c⦄)
    (t : τ)
    : ⦃fun s _ c => R s t c⦄
      xs.mapM f
      ⦃fun r s _ c => r = (List.mapThread g xs t).1 ∧ R s (List.mapThread g xs t).2 c⦄ := by
  induction xs generalizing t with
  | nil =>
    rw [List.mapM_nil]
    vcgen
    all_goals simp_all [List.mapThread]
  | cons x xs ih =>
    have h1 := hf x (by simp) t
    have h2 := ih (fun y hy => hf y (by simp [hy])) (g x t).2
    clear ih hf
    rw [List.mapM_cons]
    vcgen
    all_goals simp_all [List.mapThread]

theorem Array.mapM_StateT_spec
    {σ τ α β : Type} (R : σ → τ → CompilerM.State → Prop) (g : α → τ → β × τ)
    (f : α → StateT σ CompilerM β) (xs : Array α)
    (hf
      : ∀ x ∈ xs, ∀ t, ⦃fun s _ c => R s t c⦄ f x ⦃fun r s _ c => r = (g x t).1 ∧ R s (g x t).2 c⦄)
    (t : τ)
    : ⦃fun s _ c => R s t c⦄
      xs.mapM f
      ⦃fun r s _ c =>
        r = (List.mapThread g xs.toList t).1.toArray ∧ R s (List.mapThread g xs.toList t).2 c⦄ := by
  have := List.mapM_StateT_spec R g f xs.toList (fun x hx => hf x (Array.mem_def.2 hx)) t
  rw [Array.mapM_eq_mapM_toList]
  vcgen with finish

end Lean.Compiler.LCNF
