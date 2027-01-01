module

public import Verif.VerifiedLcnfImpure.Passes.Visibility
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.EnvOnly
import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CompilerM

/-!
`inferVisibility` (`inferVisibility_correct`) returns its input and changes at most the environment,
where it marks declarations as public and their bodies as exported.
-/

@[expose] public section

namespace Lean.Compiler.LCNF

open CompilerM

theorem inferVisibility_correct
    {phase : Phase} {d d' : Array (Decl phase.toPurity)} {ctx : CompilerM.Context}
    {s s' : CompilerM.State} (h : (inferVisibility phase).run d ctx s = .ok (d', s'))
    : d' = d ∧ s' = { s with env := s'.env } := by
  simp only [inferVisibility] at h
  obtain ⟨e, s₁, h₁, h⟩ := CompilerM.bind_eq_ok h
  rw [EnvOnly.getEnv ctx s e s₁ h₁] at h
  split at h
  · obtain ⟨_, s₂, h₂, h₃⟩ := CompilerM.bind_eq_ok h
    cases h₃
    refine ⟨rfl, ?_⟩
    have hs :=
      EnvOnly.forIn d _
        (fun decl _ =>
          EnvOnly.bind EnvOnly.getEnv fun e => by
            split
            · simp only [isTracingEnabledFor_eq, pure_bind, Bool.false_eq_true, ↓ reduceIte]
              exact EnvOnly.keepEnv _ fun _ => EnvOnly.pure _
            · exact EnvOnly.pure _)
        ctx _ _ _ h₂
    rw [hs]
  · cases h
    exact ⟨rfl, rfl⟩

end Lean.Compiler.LCNF
