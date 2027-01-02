module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.InferBorrow.Syn
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ReadIn
import all Lean.Compiler.LCNF.Basic

/-!
`inferBorrow` keeps the `reset` targets dead (`Code.ResetsDead`): it only changes borrow
annotations, so the code reads the same variables.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.InferBorrowSpec

open Sem

theorem Code.BorrowEq.readIn_iff {c₁ c₂ : Code .impure} (h : Code.BorrowEq c₁ c₂)
    : ∀ (JL : FVarId → FVarId → Prop) (y : FVarId), Code.ReadIn JL c₂ y ↔ Code.ReadIn JL c₁ y := by
  induction h using
    Code.BorrowEq.rec
      (motive_2 := fun alts₁ alts₂ _ =>
        ∀ (JL : FVarId → FVarId → Prop) (y : FVarId),
          Alts.ReadIn JL alts₂ y ↔ Alts.ReadIn JL alts₁ y)
  case jp hp _ _ ihb ihk =>
    intro JL y
    simp only [Code.ReadIn, ihk, hp.fvarIds]
    exact Code.ReadIn.congr_iff fun j z => by grind
  all_goals grind [Code.ReadIn, Alts.ReadIn]

theorem Code.BorrowEq.resetsDead {c₁ c₂ : Code .impure} (h : Code.BorrowEq c₁ c₂)
    : ∀ (JL : FVarId → FVarId → Prop), Code.ResetsDead JL c₁ → Code.ResetsDead JL c₂ := by
  induction h using
    Code.BorrowEq.rec
      (motive_2 := fun alts₁ alts₂ _ =>
        ∀ (JL : FVarId → FVarId → Prop), Alts.ResetsDead JL alts₁ → Alts.ResetsDead JL alts₂)
  case jp hp hb _ ihb ihk =>
    intro JL hr
    simp only [Code.ResetsDead] at hr ⊢
    refine ⟨ihb JL hr.1, ihk _ ?_⟩
    rw [hp.fvarIds]
    exact Code.ResetsDead.mono _ (fun j _ z hz => by grind [Code.BorrowEq.readIn_iff]) hr.2
  all_goals grind [Code.ResetsDead, Alts.ResetsDead, Code.BorrowEq.readIn_iff]

theorem Rel.resetsDead {d₁ d₂ : Decl .impure} (hr : Rel d₁ d₂) (h : Decl.ResetsDead d₁)
    : Decl.ResetsDead d₂ := by
  have hv := hr.value
  unfold Decl.ResetsDead at *
  rcases hv₁ : d₁.value with c | e <;> rcases hv₂ : d₂.value with c' | e' <;> rw [hv₁, hv₂] at hv
    <;> rw [hv₁] at h <;> simp only [DeclValue.BorrowEq] at hv
  · exact hv.resetsDead _ h
  all_goals first | exact hv.elim | trivial

end Lean.Compiler.LCNF.InferBorrowSpec
