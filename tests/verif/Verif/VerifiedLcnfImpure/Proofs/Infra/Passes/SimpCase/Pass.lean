module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.SimpCase.Spec
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CompilerM
import all Lean.Compiler.LCNF.Basic

/-!
The monadic `simpCase` pass of `Passes/SimpCase.lean` computes the pure specifications of
`Proofs/Infra/Passes/SimpCase/Spec.lean`, in every context and state, without throwing.
-/

@[expose] public section

set_option experimental.vcgen true

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF

@[spec]
theorem addDefaultAlt_spec (alts : Array (Alt .impure))
    : ⦃fun _ _ => True⦄ addDefaultAlt alts ⦃fun r _ _ => r = SimpCaseSpec.addDefaultAlt alts⦄ := by
  vcgen [addDefaultAlt] invariants
    · fun pref _ (b : Array (Alt .impure) × Bool) _ _ =>
        b.1 = (pref.filter (! Code.alphaEqv ·.getCode (getMaxOccs alts).1.getCode)).toArray
  case vc1 | vc2 | vc4 =>
    simp only [SimpCaseSpec.addDefaultAlt]
    repeat' split
    all_goals first | rfl | contradiction | (rcases alts with ⟨alts⟩; simp)
  case vc3 => rfl
  case vc7 =>
    rename_i alt hne heq
    have : alt ∈ alts := by rw [Array.mem_def, ‹alts.toList = _›, ← heq]; simp
    cases alt with
    | ctorAlt info k => exact hne info k rfl
    | default k =>
      refine ‹¬((decide (alts.size ≤ 1) || _) = true)› ?_
      simp only [Bool.or_eq_true, Array.any_eq_true']
      exact Or.inr ⟨_, this, rfl⟩
    | alt _ _ _ h => nomatch h
  all_goals simp_all (config := { zetaDelta := true }) [List.filter_append]

@[spec]
theorem simplifyCases_spec (c : Cases .impure)
    : ⦃fun _ _ => True⦄ simplifyCases c ⦃fun r _ _ => r = SimpCaseSpec.simplifyCases c⦄ := by
  vcgen [simplifyCases]
  all_goals simp_all (config := { zetaDelta := true }) [SimpCaseSpec.simplifyCases]

@[spec]
theorem Code.simpCase_spec (code : Code .impure)
    : ⦃fun _ _ => True⦄ code.simpCase ⦃fun r _ _ => r = SimpCaseSpec.Code.simpCase code⦄ := by
  induction code using Code.simpCase.induct
  case case1 c ih =>
    have hm :=
      Array.mapMonoM_spec c.alts
        (fun x => x.mapCodeM fun x => x.simpCase)
        (fun alt => alt.updateCode (SimpCaseSpec.Code.simpCase alt.getCode))
        (fun alt h => by have := ih alt h; vcgen with finish)
    vcgen [Code.simpCase]
    simp [SimpCaseSpec.Code.simpCase]
  all_goals
    vcgen [Code.simpCase]
    simp [SimpCaseSpec.Code.simpCase, Code.updateCont!, Code.updateFun!]

@[spec]
theorem Decl.simpCase_spec (decl : Decl .impure)
    : ⦃fun _ _ => True⦄ decl.simpCase ⦃fun r _ _ => r = SimpCaseSpec.Decl.simpCase decl⦄ := by
  have :=
    DeclValue.mapCodeM_spec (·.simpCase) SimpCaseSpec.Code.simpCase decl.value fun c _ =>
      Code.simpCase_spec c
  vcgen [Decl.simpCase]
  subst_vars
  rfl

theorem simpCase_run_spec (decls : Array (Decl .impure))
    : ⦃fun _ _ => True⦄
      simpCase.run decls
      ⦃fun r _ _ => r = decls.map SimpCaseSpec.Decl.simpCase⦄ :=
  Pass.mkPerDeclaration_run_spec `simpCase .impure Decl.simpCase 0 SimpCaseSpec.Decl.simpCase
    Decl.simpCase_spec decls

/-! ## Plain forms -/

theorem Code.simpCase_run (code : Code .impure) (ctx : CompilerM.Context) (s : CompilerM.State)
    : ∃ s', code.simpCase ctx s = .ok (SimpCaseSpec.Code.simpCase code, s') :=
  CompilerM.run_of_returns (Code.simpCase_spec code) ctx s

theorem Decl.simpCase_run (decl : Decl .impure) (ctx : CompilerM.Context) (s : CompilerM.State)
    : ∃ s', decl.simpCase ctx s = .ok (SimpCaseSpec.Decl.simpCase decl, s') :=
  CompilerM.run_of_returns (Decl.simpCase_spec decl) ctx s

theorem simpCase_run (decls : Array (Decl .impure)) (ctx : CompilerM.Context) (s : CompilerM.State)
    : ∃ s', simpCase.run decls ctx s = .ok (decls.map SimpCaseSpec.Decl.simpCase, s') :=
  CompilerM.run_of_returns (simpCase_run_spec decls) ctx s

/-- The result of running the pass is determined by the specification. -/
theorem simpCase_run_eq
    {decls : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    {decls' : Array (Decl .impure)} (h : simpCase.run decls ctx s = .ok (decls', s'))
    : decls' = decls.map SimpCaseSpec.Decl.simpCase := by
  obtain ⟨s'', h'⟩ := simpCase_run decls ctx s
  rw [h] at h'
  cases h'
  rfl

end Lean.Compiler.LCNF
