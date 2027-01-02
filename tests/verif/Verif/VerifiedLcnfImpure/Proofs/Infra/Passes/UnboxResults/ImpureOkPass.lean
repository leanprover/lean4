module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.UnboxResults.Typed
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.SetsFollow
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureOkMap
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.BoxingInput
import all Lean.Compiler.LCNF.Basic

/-!
`unboxResults` turns the output of `toImpure` (`ToImpureOk`) into declarations satisfying the
invariant maintained by the passes before `explicitBoxing` (`ImpureOk ⟨false, false⟩`), while
preserving `Decl.PreRC` and `PassFrame`.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.UnboxResultsSpec

open Sem InternalizeSpec ExplicitBoxingSpec

theorem toImpureStateOk_letsFresh
    {s : CompilerM.State} {ctx : CompilerM.Context} (h₀ : ToImpureStateOk s ctx)
    : LetsFresh s.ngen s.lctx :=
  fun _ ⟨i, hi, hy⟩ => hy ▸ (h₀.lctxFresh i hi).1

theorem toImpureOk_run_out
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h₀ : ToImpureOk decls s ctx) (h : unboxResults.run decls ctx s = .ok (decls', s'))
    : PerDeclOut StoreEq (fun d d' g₁ g₂ => Decl.UR s.resultLayouts g₁ g₂ d d')
        decls.toList decls'.toList s s'
      ∧ LetsFresh s'.ngen s'.lctx := by
  have hpre_unbox : ∀ d ∈ decls, ∀ c, d.value = .code c → Code.PreUnbox c := fun d hd c hc => by
    have ht := (h₀.typed d hd).2.2
    rw [hc] at ht
    exact code_preUnbox_of_impureTyped ht
  have htc : ∀ d ∈ decls, ∀ c, d.value = .code c → Code.TypesClosed c := fun d hd c hc =>
    (h₀.typesClosed d hd).code hc
  have hsc : ∀ d ∈ decls, ∀ c, d.value = .code c → Code.SsetTypesClosed c := fun d hd c hc =>
    (h₀.impureTypesKnown d hd).extraTypesClosed.2.2 c hc
  obtain ⟨ds'', s'', hrun, ho, hlf⟩ :=
    unboxResults_run_spec decls ctx s (fun d hd => h₀.wf.decls d hd) hpre_unbox
      h₀.lctx htc hsc h₀.ngen (toImpureStateOk_letsFresh h₀.toToImpureStateOk) h₀.vars
  rw [h] at hrun
  cases hrun
  exact ⟨ho, hlf⟩

theorem ImpureOk.unboxResults
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h₀ : ToImpureOk decls s ctx) (h : unboxResults.run decls ctx s = .ok (decls', s'))
    : ImpureOk ⟨false, false⟩ decls' s' ∧ (∀ x ∈ decls', Decl.PreRC x) ∧ PassFrame decls s decls' s' := by
  obtain ⟨ho, hlf'⟩ := toImpureOk_run_out h₀ h
  have hex : ∀ d' ∈ decls', ∃ d ∈ decls, Decl.UR s.resultLayouts s.ngen s'.ngen d d' := fun d' hd' =>
    ho.rel.exists_of_mem_array hd'
  have henv : s'.env = s.env := ho.srel.1
  have hsig : s'.impureSigs = s.impureSigs := ho.srel.2.1
  have hcache : s'.auxDeclCache = s.auxDeclCache := ho.srel.2.2.2.1
  have hrl : s'.resultLayouts = s.resultLayouts := ho.srel.2.2.2.2
  have hpos : ∀ (f : Name) (rl : ResultLayout), s.resultLayouts[f]? = some rl → 0 < rl.numObjs :=
    fun f rl hrf => (h₀.resultLayoutsOk f rl hrf).1
  have hsigs_rl : ∀ f, (s.sigs.params f).isSome → s.sigs.resultLayout f = s.resultLayouts[f]? := by
    intro f hf
    simp only [CompilerM.StateModel.sigs, Sigs.params, Sigs.resultLayout] at hf ⊢
    cases hs : s.impureSigs[f]? <;> simp [hs] at hf ⊢
  have hpre : ∀ d' ∈ decls', Decl.PreRC d' := fun d' hd' => by
    obtain ⟨d, hd, hr⟩ := hex d' hd'
    exact hr.preRC (h₀.preRC d hd)
  have htyped : ∀ d' ∈ decls', Decl.ImpureTypedInv ⟨false, false⟩ s'.sigs d' := by
    rw [CompilerM.StateModel.sigs_eq hsig hrl]
    intro d' hd'
    obtain ⟨d, hd, hr⟩ := hex d' hd'
    have hsigs_d : s.sigs.resultLayout d.name = s.resultLayouts[d.name]? := by
      simp [CompilerM.StateModel.sigs, Sigs.resultLayout, h₀.saved d hd]
    exact hr.impureTypedInv hsigs_rl hsigs_d hpos (h₀.wf.decls d hd) (h₀.ngen d hd)
      (h₀.preRC d hd) (h₀.ctorArity d hd) (h₀.resultLayoutsCtorOk d hd) (h₀.typedInv d hd)
  have hsf₀ : ∀ d ∈ decls, Decl.SetsFollow d := fun d hd =>
    Decl.setsFollow_of_typed (h₀.typedInv d hd)
  refine ⟨?_, hpre, ?_⟩
  · exact {
      wf := decls_ur_wf h₀.wf h₀.ngen ho.rel
      typed := htyped
      names := BoxingNamesFree.of_rel h₀.names hex
        (fun _ _ _ hr => hr.name_eq)
        (fun _ _ _ hr _ hv _ hf => hr.refs hv hf)
      vars := ho.disj
      lctx := fun d' hd' => ho.inl d' (Array.mem_toList_iff.2 hd')
      lctxTypes := ho.fr.types h₀.lctxTypes.typesClosed
      ngen := fun d' hd' => by
        obtain ⟨d, hd, hr⟩ := hex d' hd'
        exact NGenFresh.of_genRange h₀.ngen ho.ngle fun x hx =>
          (hr.vars_sub x hx).imp (fun hm => ⟨d, hd, hm⟩) id
      letsFresh := hlf'
      sigsKnown := fun d' hd' => by
        obtain ⟨d, hd, hr⟩ := hex d' hd'
        exact SigsKnown.of_rel
          (by unfold SigsKnown; cases hv : d.value with
              | code c => exact h₀.sigsKnown d hd c hv | extern => trivial)
          (fun _ h => by rwa [hsig])
          (fun _ hv _ hf => hr.refs hv hf)
      saved := fun d' hd' => by
        obtain ⟨d, hd, hr⟩ := hex d' hd'
        exact ⟨
          d.toSignature,
          by rw [hsig, hr.name_eq]; exact h₀.saved d hd,
          hr.type_eq.symm,
          by rw [hr.params_eq]
        ⟩
      sigImpureTypesKnown := by rw [hsig]; exact h₀.sigImpureTypesKnown
      builtinSigs := by rw [hsig]; exact h₀.builtinSigs
      builtinNames := fun d' hd' => by
        obtain ⟨d, hd, hr⟩ := hex d' hd'
        rw [hr.name_eq]; exact h₀.builtinNames d hd
      ctorArity := fun d' hd' => by
        obtain ⟨d, hd, hr⟩ := hex d' hd'
        exact hr.ctorArity (h₀.ctorArity d hd)
      reuseSizes := fun d' hd' => by
        have := hpre d' hd'
        rw [Decl.preRC_iff] at this
        unfold Decl.ReuseSizes
        rcases hv : d'.value with c | e <;> rw [hv] at this
        · exact Code.reuseSizes_of_letValuesNoMemory this.2
        · trivial
      resetsDead := fun d' hd' => Decl.resetsDead_of_preRC (hpre d' hd')
      impureTypesKnown := fun d' hd' => by
        obtain ⟨d, hd, hr⟩ := hex d' hd'
        exact hr.impureTypesKnown (h₀.impureTypesKnown d hd)
      casesObj := fun d' hd' => by
        obtain ⟨d, hd, hr⟩ := hex d' hd'
        exact hr.casesObjTy (h₀.resultLayoutsCtorOk d hd) (h₀.casesObj d hd)
      builtinsExtern := by rw [henv]; exact h₀.builtinsExtern
      covered := fun d' hd' => by
        obtain ⟨d, hd, hr⟩ := hex d' hd'
        exact ⟨
          (Decl.ctorsCoveredR_iff_of_preRC (hpre d' hd')).2
            (hr.ctorsCovered (h₀.wf.decls d hd) (hsf₀ d hd) (h₀.ctorsCovered d hd)),
          Decl.reuseCovered_of_preRC (hpre d' hd')
        ⟩
      casesImpureTypesKnown := fun d' hd' => by
        obtain ⟨d, hd, hr⟩ := hex d' hd'
        exact hr.casesImpureTypesKnown (h₀.casesImpureTypesKnown d hd)
    }
  · exact PassFrame.of_listRel
      (fun x x' hr => ⟨hr.name_eq, congrArg Array.size hr.params_eq, fun ⟨c', hc'⟩ =>
        let ⟨c, _, _, _, hc, _, _, _⟩ := hr.code_right hc'; ⟨c, hc⟩⟩)
      ho.rel henv hcache hsig hrl

end Lean.Compiler.LCNF.UnboxResultsSpec
