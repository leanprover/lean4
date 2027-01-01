module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ElimDead.LCtx
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ElimDead.Syn
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ElimDead.Cover
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ElimDead.Dead
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureOkMap
import all Lean.Compiler.LCNF.Basic

/-! `elimDeadVars` keeps the facts that the passes before `explicitBoxing` maintain (`ImpureOk`). -/

@[expose] public section

namespace Lean.Compiler.LCNF.ElimDeadSpec

open Sem ExplicitBoxingSpec

/-- `elimDead` adds no applications. -/
theorem Code.ED.refs
    {c : Code .impure} {s : Used} {c' : Code .impure} {s' : Used} (h : Code.ED c s c' s')
    : ∀ f, Code.Refs c' f → Code.Refs c f := by
  induction h using
      Code.ED.rec (motive_2 := fun alts _ alts' _ _ => ∀ f, Alts.Refs alts' f → Alts.Refs alts f)
    <;> grind [Code.Refs, Alts.Refs]

/-- `elimDeadVars` keeps the facts of `ImpureOk` of a declaration. -/
theorem Decl.elimDeadVars_mapOk
    {st : ImpureStage} (hb : st.borrows = false)
    {S : Sigs} {d : Decl .impure}
    (hwf : Decl.WF d) (hty : Decl.ImpureTypedInv st S d) (har : Decl.CtorArity d)
    (hrs : Decl.ReuseSizes d) (hrd : Decl.ResetsDead d) (htk : Decl.ImpureTypesKnown d)
    (hco : Decl.CasesOk CasesObjTy d) (hcov : Decl.CtorsCoveredR d ∧ Decl.ReuseCovered d)
    : MapOk st st S Decl.elimDeadVars d := by
  have hrc : ∀ c, d.value = .code c → Code.NoRC c := fun c hc => by
    have := hty.preBoxing; unfold Decl.PreBoxing at this; rw [hc] at this; exact this.1
  refine ⟨
    rfl,
    fun x hx => Decl.vars_elimDeadVars d hx,
    fun c' hv f hf => ?_,
    DeclValue.code_of_mapCode,
    Decl.elimDeadVars_wf hwf,
    Decl.elimDeadVars_impureTypedInv hb hwf hrc hty,
    Decl.elimDeadVars_allH har,
    Decl.elimDeadVars_reuseSizes hrs,
    Decl.elimDeadVars_resetsDead hwf hrc hrd,
    Decl.elimDeadVars_impureTypesKnown htk,
    Decl.elimDeadVars_allH hco,
    Decl.elimDeadVars_cov d (Decl.setsFollow_of_typed hty) hcov,
    Decl.elimDeadVars_allH
  ⟩
  rcases hc : d.value with c | e
    <;> simp only [Decl.value_elimDeadVars, hc, DeclValue.mapCode] at hv <;> cases hv
  exact ⟨c, rfl, (Code.ed_elimDead c _).refs f hf⟩

/--
`elimDeadVars` keeps the facts that the passes before `explicitBoxing` maintain, before
`inferBorrow`.
-/
theorem ImpureOk.elimDeadVars
    {st : ImpureStage} (hb : st.borrows = false)
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (hok : ImpureOk st decls s)
    (h
      : (LCNF.elimDeadVars (phase := .impure) (occurrence := 0)).run decls ctx s = .ok (decls', s'))
    : ImpureOk st decls' s' ∧ PassFrame decls s decls' s' := by
  obtain ⟨hs, hfr, hl⟩ := elimDeadVars_run_lctx h hok.wf hok.impureTypesKnown hok.vars hok.lctx
  have he := elimDeadVars_run_eq h
  subst he
  exact hok.map
    (fun d hd =>
      Decl.elimDeadVars_mapOk hb (hok.wf.decls d hd) (hok.typed d hd) (hok.ctorArity d hd)
        (hok.reuseSizes d hd) (hok.resetsDead d hd) (hok.impureTypesKnown d hd) (hok.casesObj d hd)
        (hok.covered d hd))
    hs hl hfr

end Lean.Compiler.LCNF.ElimDeadSpec
