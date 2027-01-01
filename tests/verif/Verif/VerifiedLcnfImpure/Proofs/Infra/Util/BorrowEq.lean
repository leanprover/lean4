module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Wp
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CasesTypes
import all Lean.Compiler.LCNF.Basic

/-!
Parameters that agree up to their borrow annotations (`Params.BorrowEq`), as `insertResetReuse` and
`inferBorrow` produce them.
-/

@[expose] public section

namespace Lean.Compiler.LCNF

open Sem
open Sem.Impure

/-- `p₂` is `p₁` with a possibly different borrow annotation. -/
def Param.BorrowEq (p₁ p₂ : Param .impure) : Prop := p₂ = { p₁ with borrow := p₂.borrow }

def Params.BorrowEq (ps₁ ps₂ : Array (Param .impure)) : Prop :=
  AlphaEqv.ListRel Param.BorrowEq ps₁.toList ps₂.toList

theorem Param.BorrowEq.fvarId {p₁ p₂ : Param .impure} (h : Param.BorrowEq p₁ p₂)
    : p₂.fvarId = p₁.fvarId := by
  unfold Param.BorrowEq at h; rw [h]

theorem Param.BorrowEq.type {p₁ p₂ : Param .impure} (h : Param.BorrowEq p₁ p₂)
    : p₂.type = p₁.type := by
  unfold Param.BorrowEq at h; rw [h]

theorem Params.BorrowEq.refl (ps : Array (Param .impure)) : Params.BorrowEq ps ps := by
  rcases ps with ⟨l⟩
  simp only [Params.BorrowEq]
  induction l with
  | nil => trivial
  | cons p l ih => exact ⟨by cases p; rfl, ih⟩

theorem Params.BorrowEq.trans
    {ps₁ ps₂ ps₃ : Array (Param .impure)}
    (h₁ : Params.BorrowEq ps₁ ps₂) (h₂ : Params.BorrowEq ps₂ ps₃)
    : Params.BorrowEq ps₁ ps₃ := by
  rcases ps₁ with ⟨l₁⟩
  rcases ps₂ with ⟨l₂⟩
  rcases ps₃ with ⟨l₃⟩
  simp only [Params.BorrowEq] at *
  induction l₁ generalizing l₂ l₃ with
  | nil => cases l₂ <;> cases l₃ <;> simp_all
  | cons p₁ l₁ ih =>
    rcases l₂ with _ | ⟨p₂, l₂⟩ <;> rcases l₃ with _ | ⟨p₃, l₃⟩
      <;> simp only [AlphaEqv.ListRel] at h₁ h₂ ⊢
    refine ⟨?_, ih _ h₁.2 _ h₂.2⟩
    have e₁ := h₁.1
    have e₂ := h₂.1
    simp only [Param.BorrowEq] at e₁ e₂ ⊢
    cases p₁
    cases p₂
    cases p₃
    simp_all

@[grind →]
theorem Params.BorrowEq.fvarIds {ps₁ ps₂ : Array (Param .impure)} (h : Params.BorrowEq ps₁ ps₂)
    : ps₂.toList.map (·.fvarId) = ps₁.toList.map (·.fvarId) := by
  rcases ps₁ with ⟨l₁⟩
  rcases ps₂ with ⟨l₂⟩
  simp only [Params.BorrowEq] at h
  simp only
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp_all [AlphaEqv.ListRel]
  | cons p₁ l₁ ih =>
    rcases l₂ with _ | ⟨p₂, l₂⟩ <;> simp only [AlphaEqv.ListRel] at h
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨by rw [h.1], ih _ h.2⟩

theorem Params.BorrowEq.size_eq {ps₁ ps₂ : Array (Param .impure)} (h : Params.BorrowEq ps₁ ps₂)
    : ps₂.size = ps₁.size := by
  have := congrArg List.length h.fvarIds
  simpa using this

theorem Params.BorrowEq.types_eq
    : ∀ {ps₁ ps₂ : List (Param .impure)},
      AlphaEqv.ListRel Param.BorrowEq ps₁ ps₂ → ps₂.map (·.type) = ps₁.map (·.type)
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨hp, hps⟩ => by simp only [List.map_cons, Params.BorrowEq.types_eq hps]; rw [hp]
  | [], _ :: _, h
  | _ :: _, [], h =>
    h.elim

theorem Params.BorrowEq.knownImpureTy_list
    : ∀ {ps₁ ps₂ : List (Param .impure)},
      AlphaEqv.ListRel Param.BorrowEq ps₁ ps₂ → (∀ p ∈ ps₁, KnownImpureTy p.type)
        → ∀ p ∈ ps₂, KnownImpureTy p.type
  | [], [], _, _ => by simp
  | p₁ :: ps₁, p₂ :: ps₂, h, hk => by
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · rw [h.1]; exact hk p₁ List.mem_cons_self
    · exact knownImpureTy_list h.2 (fun q hq => hk q (List.mem_cons_of_mem _ hq)) p hp
  | [], _ :: _, h, _
  | _ :: _, [], h, _ =>
    h.elim

theorem Params.BorrowEq.knownImpureTy
    {ps₁ ps₂ : Array (Param .impure)}
    (h : Params.BorrowEq ps₁ ps₂) (hk : ∀ p ∈ ps₁.toList, KnownImpureTy p.type)
    : ∀ p ∈ ps₂.toList, KnownImpureTy p.type :=
  Params.BorrowEq.knownImpureTy_list h hk

theorem Params.BorrowEq.bindAll {ρ : ValEnv}
    : {ps₁ ps₂ : List (Param .impure)} → AlphaEqv.ListRel Param.BorrowEq ps₁ ps₂ → (vs : List Val)
      → ρ.bindAll ps₂ vs = ρ.bindAll ps₁ vs
  | [], [], _, _ => rfl
  | _ :: _, _ :: _, _, [] => by simp
  | _ :: _, _ :: _, h, _ :: _ => by simp only [ValEnv.bindAll_cons, h.1.fvarId]; exact bindAll h.2 _
  | [], _ :: _, h, _
  | _ :: _, [], h, _ =>
    h.elim

theorem Params.BorrowEq.hasTys
    : {ps₁ ps₂ : List (Param .impure)} → AlphaEqv.ListRel Param.BorrowEq ps₁ ps₂
      → ∀ {vs}, Val.HasTys ps₁ vs → Val.HasTys ps₂ vs
  | [], [], _, [], _ => trivial
  | _ :: _, _ :: _, h, _ :: _, ⟨hv, hvs⟩ => ⟨h.1.type.symm ▸ hv, hasTys h.2 hvs⟩
  | [], [], _, _ :: _, h
  | _ :: _, _ :: _, _, [], h =>
    h.elim
  | [], _ :: _, h, _, _
  | _ :: _, [], h, _, _ =>
    h.elim

end Lean.Compiler.LCNF
