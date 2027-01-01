module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.Spec
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Cover
import all Lean.Compiler.LCNF.Basic

/-!
`insertResetReuse` keeps `Code.CtorsCoveredR` and turns it into `Code.ReuseCovered` for the
allocations that it turns into `reuse`s (`Code.RRCore.covered`): the `reset`s that it inserts do not
end the sets after an allocation (`Code.setsAfterR`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ResetReuseSpec

open Sem

theorem IsReconstruct.setsAfterR_nil {x : FVarId} {info : CtorInfo} {c : Code .impure}
    (h : IsReconstruct x info c) (r : FVarId) : Code.setsAfterR r c = ([], []) := by
  obtain ⟨hpos, _, _, hgo⟩ := h
  rcases hsz : info.size with _ | n
  · omega
  · rw [hsz] at hgo
    cases c with
    | «let» d _ => simp [IsReconstructGo] at hgo; simp [Code.setsAfterR, hgo.1, LetValue.isReset]
    | _ => exact hgo.elim

theorem Code.RRCore.setsAfterR
    {allowRec : Bool} {R : Resettable} {W : Tokens} {c₁ c₂ : Code .impure}
    (h : Code.RRCore allowRec R W c₁ c₂) (r : FVarId)
    : Code.setsAfterR r c₂ = Code.setsAfterR r c₁ := by
  induction h using Code.RRCore.rec (motive_2 := fun _ _ _ _ _ _ => True)
    <;> grind [coverage, IsReconstruct.setsAfterR_nil]

theorem Code.RRCore.covered
    {allowRec : Bool} {R : Resettable} {W : Tokens} {c₁ c₂ : Code .impure}
    (h : Code.RRCore allowRec R W c₁ c₂) (hc : Code.CtorsCoveredR c₁) (hr : Code.ReuseCovered c₁)
    : Code.CtorsCoveredR c₂ ∧ Code.ReuseCovered c₂ := by
  induction h using
      Code.RRCore.rec
        (motive_2 := fun _ _ _ alts₁ alts₂ _ =>
          Alts.CtorsCoveredR alts₁ → Alts.ReuseCovered alts₁
            → Alts.CtorsCoveredR alts₂ ∧ Alts.ReuseCovered alts₂)
  case «let» | reuse | reset =>
    simp only [Code.ctorsCoveredR_let_iff, Code.reuseCovered_let_iff] at *
    grind [coverage, Code.RRCore.setsAfterR]
  all_goals grind [coverage]

end Lean.Compiler.LCNF.ResetReuseSpec
