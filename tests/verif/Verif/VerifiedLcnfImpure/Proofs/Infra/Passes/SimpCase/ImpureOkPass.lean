module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.SimpCase.Cover
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.SimpCase.LCtx
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.SimpCase.Typed
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.SimpCase.Dead
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureOkMap
import all Lean.Compiler.LCNF.Basic

/-! `simpCase` keeps the facts that the passes before `explicitBoxing` maintain (`ImpureOk`). -/

@[expose] public section

set_option experimental.vcgen true

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF.SimpCaseSpec

open Sem ExplicitBoxingSpec

theorem Decl.vars_simpCase
    (hexpr : ExprEqvSpec)
    (decl : Decl .impure)
    {x : FVarId} (h : x ∈ Decl.vars (SimpCaseSpec.Decl.simpCase decl))
    : x ∈ Decl.vars decl := by
  unfold Decl.vars at *
  rw [List.mem_append] at h ⊢
  rcases h with h | h
  · exact .inl h
  · right
    rcases hv : decl.value with c | e
      <;> simp only [Decl.value_simpCase, hv, DeclValue.mapCode] at h ⊢
    · exact ((Code.sc_simpCase c).facts hexpr).binders.subset h
    · exact h

theorem Decl.simpCase_lctx
    (hexpr : ExprEqvSpec)
    (decl : Decl .impure)
    (hwf : Decl.WF decl) (hk : Decl.ImpureTypesKnown decl) (hpre : Decl.PreBoxing decl)
    : DeclLCtxSpec LCNF.Decl.simpCase SimpCaseSpec.Decl.simpCase decl := by
  intro post
  rcases decl with ⟨sig, value, r, inl⟩
  cases value with
  | code c =>
    have := Code.simpCase_lctx_all hexpr c (fun c' ctx s => post ⟨sig, .code c', r, inl⟩ ctx s)
    simp only [LCNF.Decl.simpCase, DeclValue.mapCodeM_code]
    vcgen [-Code.simpCase_spec]
    · rename_i hl _
      unfold Decl.PreBoxing at hpre
      exact ⟨((Decl.inLCtx_code rfl).1 hl).2, hwf.hygienic rfl, hk.typesClosed, hk.2.2, hpre.1⟩
    · rename_i hl hpost s' ho
      obtain ⟨l, rfl, hfr, hc⟩ := ho
      have hu := hwf.uniqueBinders
      unfold Decl.UniqueBinders at hu
      have hp : ∀ x ∈ Decl.paramIds ⟨sig, .code c, r, inl⟩, x ∉ Code.binders c := fun x hx hb =>
        (List.nodup_append.1 hu).2.2 x hx x hb rfl
      refine hpost l (hfr.mono fun x hx => by unfold Decl.vars; exact List.mem_append_right _ hx)
        ((Decl.inLCtx_code rfl).2 ⟨fun q hq => ?_, hc⟩)
      have hq' := hp q.fvarId (List.mem_map_of_mem hq)
      rw [hfr.params _ hq', hfr.lets _ hq']
      exact hl.1 q hq
  | extern e =>
    simp only [LCNF.Decl.simpCase, DeclValue.mapCodeM_extern]
    vcgen
    rename_i hl hpost
    exact hpost _ (LCtxFrame.refl _ _) hl

theorem simplifyCases_hasLetValues
    {f : Name} (c : Cases .impure) (h : Code.HasLetValues f (simplifyCases c))
    : Code.HasLetValues f (.cases c) := by
  have hiff : ∀ cs : Cases .impure, Code.HasLetValues f (.cases cs) ↔ ∃ a ∈ cs.alts, Code.HasLetValues f a.getCode := by
    intro ⟨_, _, _, ⟨alts⟩⟩
    simp only [Code.HasLetValues, Cases.alts, List.mem_toArray]
    induction alts with
    | nil => simp [Alts.HasLetValues]
    | cons a alts ih => cases a <;> simp [Alts.HasLetValues, Alt.getCode, ih]
  rw [hiff]
  rcases simplifyCases_cases c with he | ⟨a, ha, he⟩ | he <;> rw [he] at h
  · simp [Code.HasLetValues] at h
  · obtain ⟨a', ha', he'⟩ := simplifiedAlts_mem ha
    exact ⟨a', ha', he' ▸ h⟩
  · rw [hiff, Cases.alts_updateAlts] at h
    obtain ⟨a, ha, h⟩ := h
    obtain ⟨a', ha', he'⟩ := simplifiedAlts_mem ha
    exact ⟨a', ha', he' ▸ h⟩

theorem Code.SC.hasLetValues {f : Name} {c c' : Code .impure} (h : Code.SC c c')
    : Code.HasLetValues f c' → Code.HasLetValues f c := by
  induction h using
    Code.SC.rec (motive_2 := fun as as' _ => Alts.HasLetValues f as' → Alts.HasLetValues f as) with
  | cases _ ih => exact fun h => ih (simplifyCases_hasLetValues _ h)
  | _ => grind [Code.HasLetValues, Alts.HasLetValues]

/-- `simpCase` keeps the facts of `ImpureOk` of a declaration, and moves to the stage after it. -/
theorem Decl.simpCase_mapOk
    (hexpr : ExprEqvSpec)
    {st : ImpureStage} {S : Sigs} {d : Decl .impure}
    (hwf : Decl.WF d) (hty : Decl.ImpureTypedInv st S d) (har : Decl.CtorArity d)
    (hrs : Decl.ReuseSizes d) (hrd : Decl.ResetsDead d) (htk : Decl.ImpureTypesKnown d)
    (hco : Decl.CasesOk CasesObjTy d) (hcov : Decl.CtorsCoveredR d ∧ Decl.ReuseCovered d)
    : MapOk st ⟨true, false⟩ S SimpCaseSpec.Decl.simpCase d := by
  refine ⟨
    rfl,
    fun x hx => Decl.vars_simpCase hexpr d hx,
    fun c' hv f hf => ?_,
    DeclValue.code_of_mapCode,
    Decl.simpCase_wf hexpr hwf,
    Decl.simpCase_impureTypedInv hty,
    Decl.simpCase_ctorArity har,
    Decl.simpCase_reuseSizes hrs,
    Decl.simpCase_resetsDead hrd,
    Decl.simpCase_impureTypesKnown htk,
    Decl.simpCase_casesOk hco,
    Decl.simpCase_cov d (Decl.setsFollow_of_typed hty) hcov,
    Decl.simpCase_casesTypes
  ⟩
  rcases hc : d.value with c | e <;> simp only [Decl.value_simpCase, hc, DeclValue.mapCode] at hv
    <;> cases hv
  exact ⟨
    c,
    rfl,
    (Code.refs_iff f c).2 (((Code.refs_iff f _).1 hf).imp (Code.sc_simpCase c).hasLet (Code.sc_simpCase c).hasLetValues)
  ⟩

/--
`simpCase` only changes the local context, at the variables of the declarations, and records its
output there.
-/
theorem simpCase_run_lctx
    {st : ImpureStage} {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context}
    {s s' : CompilerM.State}
    (hok : ImpureOk st decls s) (h : LCNF.simpCase.run decls ctx s = .ok (decls', s'))
    : s' = { s with lctx := s'.lctx }
      ∧ LCtxFrame (fun x => ∃ d ∈ decls, x ∈ Decl.vars d) s.lctx s'.lctx
      ∧ ∀ d' ∈ decls', Decl.InLCtx s'.lctx d' := by
  have hexpr := exprEqvSpec
  have ht : ⦃fun _ s₀ => s₀ = s⦄
      LCNF.simpCase.run decls
      ⦃fun r _ s'' =>
        s'' = { s with lctx := s''.lctx }
          ∧ LCtxFrame (fun x => ∃ d ∈ decls, x ∈ Decl.vars d) s.lctx s''.lctx
          ∧ ∀ d' ∈ r, Decl.InLCtx s''.lctx d'⦄ := by
    unfold LCNF.simpCase
    rw [Pass.mkPerDeclaration_run]
    exact perDecl_array_lctx _ _
      (fun d _ hx => Decl.vars_simpCase hexpr d hx)
      decls
      (fun d hd =>
        Decl.simpCase_lctx hexpr d (hok.wf.decls d hd) (hok.impureTypesKnown d hd)
          (hok.preBoxing d hd))
      hok.vars s hok.lctx
  have := CompilerM.triple_iff.1 ht ctx s rfl
  rw [h] at this
  exact this

/--
`simpCase` keeps the facts that the passes before `explicitBoxing` maintain, and moves them to the
stage after it.
-/
theorem ImpureOk.simpCase
    {st : ImpureStage} {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context}
    {s s' : CompilerM.State}
    (hok : ImpureOk st decls s) (h : LCNF.simpCase.run decls ctx s = .ok (decls', s'))
    : ImpureOk ⟨true, false⟩ decls' s' ∧ PassFrame decls s decls' s' := by
  obtain ⟨hs, hfr, hl⟩ := simpCase_run_lctx hok h
  have he := simpCase_run_eq h
  subst he
  exact hok.map
    (fun d hd =>
      Decl.simpCase_mapOk exprEqvSpec (hok.wf.decls d hd) (hok.typed d hd) (hok.ctorArity d hd)
        (hok.reuseSizes d hd) (hok.resetsDead d hd) (hok.impureTypesKnown d hd) (hok.casesObj d hd)
        (hok.covered d hd))
    hs hl hfr

end Lean.Compiler.LCNF.SimpCaseSpec
