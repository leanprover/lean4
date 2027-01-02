module

public import Verif.VerifiedLcnfImpure.Passes.SimpleGroundExpr
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.EnvOnly
import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CompilerM

/-!
`detectSimpleGround` (`detectSimpleGround_correct`) returns its input and changes at most the
environment, where it records the simple ground expressions that `EmitC` initializes statically.
-/

@[expose] public section

namespace Lean.Compiler.LCNF

open CompilerM

theorem Decl.detectSimpleGround_envOnly (d : Decl .impure) : EnvOnly d.detectSimpleGround := by
  unfold Decl.detectSimpleGround
  split
  · next code _ =>
      simp only
      split
      · refine EnvOnly.restore _ fun g => ?_
        split
        · simp only [isTracingEnabledFor_eq, pure_bind, Bool.false_eq_true, ↓ reduceIte]
          exact EnvOnly.modifyEnv _
        · exact EnvOnly.pure _
      · exact EnvOnly.pure _
  · exact EnvOnly.pure _

theorem detectSimpleGround_correct
    {d d' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h : detectSimpleGround.run d ctx s = .ok (d', s'))
    : d' = d ∧ s' = { s with env := s'.env } := by
  have h' : (do d.forM Decl.detectSimpleGround; return d : CompilerM _) ctx s = .ok (d', s') := h
  obtain ⟨_, s₁, h₁, h₂⟩ := CompilerM.bind_eq_ok h'
  cases h₂
  exact ⟨rfl, EnvOnly.forM d Decl.detectSimpleGround_envOnly ctx s _ _ h₁⟩

end Lean.Compiler.LCNF
