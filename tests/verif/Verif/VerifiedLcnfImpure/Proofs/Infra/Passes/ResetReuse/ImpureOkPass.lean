module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.TypedPass
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.LCtxDecl
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.Syn
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.Code
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureOkMap
import all Lean.Compiler.LCNF.Basic

/-!
`insertResetReuse` keeps the facts that the passes before `explicitBoxing` maintain
(`ImpureOk.resetReuse`), on input without resets.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ResetReuseSpec

open Sem ResetReuseProof ExplicitBoxingSpec

theorem Code.RRCore.refs
    {allowRec : Bool} {R : Resettable} {W : Tokens} {c₁ c₂ : Code .impure} {f : Name}
    (h : Code.RRCore allowRec R W c₁ c₂)
    : Code.Refs c₂ f → Code.Refs c₁ f := by
  induction h using
      Code.RRCore.rec (motive_2 := fun _ _ _ alts₁ alts₂ _ => Alts.Refs alts₂ f → Alts.Refs alts₁ f)
    <;> grind [Code.Refs, Alts.Refs]

theorem Rel.code
    {d₁ d₂ : Decl .impure} (hr : Rel d₁ d₂) {c₂ : Code .impure} (hv : d₂.value = .code c₂)
    : ∃ c₁, d₁.value = .code c₁ ∧ Code.RR (fun _ _ => False) (fun _ _ => False) c₁ c₂ := by
  have h := hr.value
  rw [hv] at h
  rcases hv₁ : d₁.value with c₁ | e₁ <;> rw [hv₁] at h
  · exact ⟨c₁, rfl, h⟩
  · exact h.elim

theorem Rel.covered
    {d₁ d₂ : Decl .impure} (hr : Rel d₁ d₂) (hc : Decl.CtorsCoveredR d₁ ∧ Decl.ReuseCovered d₁)
    : Decl.CtorsCoveredR d₂ ∧ Decl.ReuseCovered d₂ := by
  have hv := hr.value
  unfold Decl.CtorsCoveredR Decl.ReuseCovered at *
  rcases hv₁ : d₁.value with c | e <;> rcases hv₂ : d₂.value with c' | e'
    <;> simp only [hv₁, hv₂, DeclValue.RR] at hv hc ⊢
  · exact hv.covered hc.1 hc.2
  all_goals first | exact hv.elim | exact ⟨trivial, trivial⟩

/--
On input without resets satisfying the facts that the passes before `explicitBoxing` maintain,
`insertResetReuse` keeps these facts.
-/
theorem ImpureOk.resetReuse
    {st : ImpureStage} (hb : st.borrows = false)
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (hok : ImpureOk st decls s) (hpre : ∀ decl ∈ decls, Decl.PreRC decl)
    (h : insertResetReuse.run decls ctx s = .ok (decls', s'))
    : ImpureOk st decls' s' := by
  have hs : ∀ d ∈ decls, Pre d s := ImpureOk.resetReusePre hok
  have hrel := resetReuse_run_rel h hok.wf hpre hs
  have hex : ∀ d' ∈ decls', ∃ d ∈ decls, Rel d d' := fun d' hd' => hrel.exists_of_mem_array hd'
  have hsfr := ImpureOk.resetReuse_frame hok hpre h
  have hl := resetReuse_run_lctx h hok.wf hpre hok.vars fun d hd => ⟨hok.lctx d hd, hok.ngen d hd⟩
  have hsyn := resetReuse_syn h hok.wf hpre hs hok.ctorArity
  exact hok.of_rel hex
    (fun _ _ _ hr => hr.name_eq)
    (fun _ _ _ hr c₂ hv₂ f hf =>
      let ⟨c₁, hv₁, hb⟩ := hr.code hv₂; ⟨c₁, hv₁, hb.refs hf⟩)
    hsfr.1 (fun _ h => by rwa [hsfr.2.1])
    (decls_resetReuse_wf hok.wf hrel)
    (by rw [CompilerM.StateModel.sigs_eq hsfr.2.1 hsfr.2.2.2.2]; exact ImpureOk.resetReuse_impureTypedInv hb hok hpre h)
    hl.disj
    (fun d' hd' => hl.inl d' (Array.mem_toList_iff.2 hd'))
    (hl.fr.types hok.lctxTypes)
    (fun d' hd' =>
      NGenFresh.of_genRange hok.ngen hl.ngle fun x hx => by
        obtain ⟨d, hd, hr⟩ :=
          AlphaEqv.ListRel.exists_of_mem_right hl.vars (Array.mem_toList_iff.2 hd')
        exact (hr x hx).imp_left fun hxd => ⟨d, Array.mem_toList_iff.1 hd, hxd⟩)
    (letsFresh_step hok.letsFresh (fun d hd => hok.ngen d (Array.mem_toList_iff.1 hd))
      hl.ngle.1 hl.ngle.2 fun x hx => hl.fr.lets x hx)
    (fun d' hd' => by
      obtain ⟨d, hd, hr⟩ := hex d' hd'
      obtain ⟨sig, hsig, hag⟩ := hok.saved d hd
      exact ⟨sig, by rw [hsfr.2.1, hr.name_eq]; exact hsig, hr.impureSigAgrees hag⟩)
    (by rw [hsfr.2.1]; exact hok.sigImpureTypesKnown)
    (by rw [hsfr.2.1]; exact hok.builtinSigs)
    (fun d' hd' => (hsyn d' hd').2.2)
    (fun d' hd' => (hsyn d' hd').2.1)
    (ImpureOk.resetReuse_resetsDead hok hpre h)
    (fun d' hd' => by
      obtain ⟨d, hd, hr⟩ := hex d' hd'; exact hr.impureTypesKnown (hok.impureTypesKnown d hd))
    (resetReuse_casesOk h hok.wf hpre hs hok.casesObj)
    (fun d' hd' => by obtain ⟨d, hd, hr⟩ := hex d' hd'; exact hr.covered (hok.covered d hd))
    (fun d' hd' => by
      obtain ⟨d, hd, hr⟩ := hex d' hd'; exact hr.casesTypes (hok.casesImpureTypesKnown d hd))

end Lean.Compiler.LCNF.ResetReuseSpec
