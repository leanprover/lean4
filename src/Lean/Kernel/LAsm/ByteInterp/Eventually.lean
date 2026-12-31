/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
@[expose] public section

namespace Lean.Kernel.LAsm.ByteInterp

inductive Eventually {State : Type} (trans : State → (State → Prop) → Prop)
    (post : State → Prop) : State → Prop where
  | done {s : State} : post s → Eventually trans post s
  | step {s : State} {mid : State → Prop} :
      trans s mid → (∀ s', mid s' → Eventually trans post s') → Eventually trans post s

theorem Eventually.trans {State : Type} {trans : State → (State → Prop) → Prop}
    {p q : State → Prop} {s : State}
    (h : Eventually trans p s) (hk : ∀ s', p s' → Eventually trans q s') :
    Eventually trans q s := by
  induction h with
  | done hp => exact hk _ hp
  | step ht _ ih => exact .step ht ih

theorem Eventually.mono {State : Type} {trans : State → (State → Prop) → Prop}
    {p q : State → Prop} {s : State}
    (h : Eventually trans p s) (hpq : ∀ s', p s' → q s') :
    Eventually trans q s :=
  h.trans (fun _ hp => .done (hpq _ hp))

theorem Eventually.sim {S₁ S₂ : Type}
    {t₁ : S₁ → (S₁ → Prop) → Prop} {t₂ : S₂ → (S₂ → Prop) → Prop}
    {p₁ : S₁ → Prop} {p₂ : S₂ → Prop} (R : S₁ → S₂ → Prop)
    (hdone : ∀ a c, R a c → p₁ a → p₂ c)
    (hstep : ∀ a c K, R a c → t₁ a K → t₂ c (fun c' => ∃ a', R a' c' ∧ K a'))
    {a : S₁} {c : S₂} (hr : R a c) (h : Eventually t₁ p₁ a) : Eventually t₂ p₂ c := by
  induction h generalizing c with
  | done hp => exact .done (hdone _ _ hr hp)
  | step ht _ ih => exact .step (hstep _ _ _ hr ht) (fun _ ⟨_, hr', hk⟩ => ih _ hk hr')

end Lean.Kernel.LAsm.ByteInterp
