module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ElimDead.WF
public import Lean.Compiler.LCNF.Semantics.Impure.Wp

/-!
Facts about the pure specification of `elimDeadVars` that several of its proofs share. A value that
the pass drops produces a result if calls without arguments return (`Impure.Env.NullaryTotal`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ElimDeadSpec

open Sem
open Sem.Impure

/-- A value that `elimDead` may drop always produces some result. -/
theorem Impure.LetValue.wp_exists_of_safeToElim
    {sig : Sigs} {Δ : Env} (hΔ : Env.NullaryTotal sig Δ)
    (hnl : ∀ f ps, sig.params f = some ps → ps.isEmpty → sig.resultLayout f = none)
    {ρ : ValEnv} {type : Expr} {v : LetValue .impure} {t : Impure.Trace} {K : Impure.Post}
    (hs : v.safeToElim = true) (h : LetValue.wp sig Δ ρ type v t K)
    : ∃ r, K t r := by
  cases v with
  | fvar => simp [LetValue.safeToElim] at hs
  | fap f as =>
    simp only [LetValue.safeToElim, Array.isEmpty_iff] at hs
    subst hs
    obtain ⟨hargs, P, hP, hK⟩ := h
    obtain ⟨r, hr, ht⟩ := hΔ f t P hP
    have hrl0 : ∀ rl, sig.resultLayout f = some rl → r.HasResultLayout rl := fun rl hrl => by
      cases hf : sig f with
      | none => simp [Sigs.resultLayout, hf] at hrl
      | some fsig =>
        have hps : sig.params f = some fsig.signature.params := by simp [Sigs.params, hf]
        have htys := hargs fsig.signature.params hps
        have hemp : fsig.signature.params.isEmpty = true := by
          cases hto : fsig.signature.params.toList with
          | nil => simp [Array.toList_eq_nil_iff.1 hto]
          | cons _ _ => rw [hto] at htys; exact htys.elim
        have hnone := hnl f fsig.signature.params hps hemp
        rw [hnone] at hrl
        cases hrl
    exact ⟨r, by simpa using hK [] r hr ht hrl0⟩
  | isShared =>
    simp only [LetValue.wp, Option.Holds_bind] at h
    exact ⟨.bool true, by grind⟩
  | proj _ _ _ h' | const _ _ _ h' =>
    nomatch h'
  | _ =>
    simp only [LetValue.wp, Option.Holds_bind, Option.Holds_pure] at h
    grind

end Lean.Compiler.LCNF.ElimDeadSpec
