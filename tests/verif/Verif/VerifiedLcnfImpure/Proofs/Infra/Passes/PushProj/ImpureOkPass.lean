module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.PushProj.LCtx
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.PushProj.Typed
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.PushProj.WF
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.PushProj.Cover
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.SetsFollow
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureOkMap
import all Lean.Compiler.LCNF.Basic

/-!
`pushProj` turns the output of `toImpure` into declarations satisfying the facts that the passes
before `explicitBoxing` maintain (`ImpureOk.pushProj`), provided that the name generator generates no
variable that the local context records as a `let` declaration.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.PushProjSpec

open Sem InternalizeSpec Refine ExplicitBoxingSpec

/-! ## `let` values -/

theorem LetValue.refsVal_rename
    {σ : Ren} {f : Name} {v : LetValue .impure} (h : RefsVal f (LetValue.rename σ v))
    : RefsVal f v := by
  obtain ⟨args, he | he⟩ := h <;> cases v <;> simp_all [LetValue.rename, RefsVal]

/-! ## Declarations -/

theorem Rel.code_right
    {sinkPaps : Bool} {d d' : Decl .impure} (hr : Rel sinkPaps d d') {c' : Code .impure}
    (hv : d'.value = .code c')
    : ∃ c σ, d.value = .code c ∧ Code.Renames σ (PushProjSpec.Code.pushProj sinkPaps c) c' := by
  rcases hd : d.value with c | e
  · obtain ⟨c'', hv', hr'⟩ := hr.code (Decl.value_pushProj_code hd)
    rw [hv] at hv'
    cases hv'
    exact ⟨c, _, rfl, hr'⟩
  · have := hr.extern (Decl.value_pushProj_extern hd)
    rw [hv] at this
    cases this

theorem Rel.type_eq {sinkPaps : Bool} {d d' : Decl .impure} (hr : Rel sinkPaps d d')
    : d'.type = d.type := by
  have := congrArg (·.type) hr.eq
  simpa [Decl.pushProj] using this

theorem Rel.hasLet
    {sinkPaps : Bool} {d d' : Decl .impure} (hwf : Decl.WF d) (htc : Decl.TypesClosed d)
    (hr : Rel sinkPaps d d')
    {c' : Code .impure} (hv : d'.value = .code c')
    {p : LetValue .impure → Prop} (hp : Code.HasLet p c')
    : ∃ c, d.value = .code c ∧ Code.HasLet (fun v => ∃ σ', p (LetValue.rename σ' v)) c := by
  obtain ⟨c, σ, hc, hr'⟩ := hr.code_right hv
  exact ⟨
    c,
    hc,
    (Code.pushProj_irefines (sinkPaps := sinkPaps) (hwf.hygienic hc) (htc.code hc)).hasLet _
      (Code.Renames.hasLet _ _ _ hr' hp)
  ⟩

def Head.NoRef (f : Name) : Head → Prop
  | .let d => ¬ RefsVal f d.value
  | .letValues _ f' _ => f ≠ f'
  | _ => True

mutual

theorem Code.allH_noRef_iff (f : Name)
    : ∀ c : Code .impure, Code.AllH (Head.NoRef f) c ↔ ¬ Code.Refs c f
  | .let d k => by
    simp only [Code.AllH, Code.All, Head.lift, Code.head, Head.NoRef, Code.Refs, RefsVal,
      Code.allH_noRef_iff f k, not_or]
  | .letValues _ f' _ k _ => by
    simp only [Code.AllH, Code.All, Head.lift, Code.head, Head.NoRef, Code.Refs,
      Code.allH_noRef_iff f k, not_or, ne_eq]
  | .jp ⟨_, _, _, _, b⟩ k => by
    simp only [Code.AllH, Code.All, Head.lift, Code.head, Head.NoRef, Code.Refs,
      Code.allH_noRef_iff f b, Code.allH_noRef_iff f k, not_or, true_and]
  | .cases ⟨_, _, _, ⟨alts⟩⟩ => by
    simp only [Code.AllH, Code.All, Head.lift, Code.head, Head.NoRef, Code.Refs,
      Alts.allH_noRef_iff f alts, true_and]
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _ => by
    simp only [Code.AllH, Code.All, Head.lift, Code.head, Head.NoRef, Code.Refs,
      Code.allH_noRef_iff f k, true_and]
  | .jmp .. | .return .. | .returnValues .. | .unreach .. | .fun .. => by
    simp [Code.AllH, Code.All, Head.lift, Code.head, Head.NoRef, Code.Refs]

theorem Alts.allH_noRef_iff (f : Name)
    : ∀ alts : List (Alt .impure), Alts.AllH (Head.NoRef f) alts ↔ ¬ Alts.Refs alts f
  | [] => by simp [Alts.AllH, Alts.All, Alts.Refs]
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts => by
    simp only [Alts.AllH, Alts.All, Alts.Refs, Code.allH_noRef_iff f k,
      Alts.allH_noRef_iff f alts, not_or]

end

theorem Code.Renames.noRef (f : Name) (c₁ c₂ : Code .impure) (σ : Ren) (h : Code.Renames σ c₁ c₂)
    : Code.AllH (Head.NoRef f) c₁ → Code.AllH (Head.NoRef f) c₂ := by
  refine Code.Renames.all (fun σ c₁ c₂ h => ?_) c₁ c₂ σ h
  cases h using Code.Renames.induction with
  | let_ _ _ _ _ _ _ _ _ hv =>
    exact fun hnr hr => hnr (LetValue.refsVal_rename (hv ▸ hr))
  | _ => exact id

theorem Rel.refs
    {sinkPaps : Bool} {d d' : Decl .impure} (hwf : Decl.WF d) (htc : Decl.TypesClosed d)
    (hr : Rel sinkPaps d d')
    {c' : Code .impure} (hv : d'.value = .code c')
    {f : Name} (hf : Code.Refs c' f)
    : ∃ c, d.value = .code c ∧ Code.Refs c f := by
  obtain ⟨c, σ, hc, hr'⟩ := hr.code_right hv
  refine ⟨c, hc, Classical.byContradiction fun hnr => ?_⟩
  have h1 := (Code.allH_noRef_iff f c).2 hnr
  have h2 := (Code.pushProj_preserves (sinkPaps := sinkPaps) (hwf.hygienic hc) (htc.code hc)).allH
    (Head.NoRef f) h1
  have h3 := Code.Renames.noRef f _ _ _ hr' h2
  exact ((Code.allH_noRef_iff f c').1 h3) hf

/-! ## The pass -/

theorem _root_.Lean.Compiler.LCNF.Sem.ToImpureOk.letsFresh
    {decls : Array (Decl .impure)} {s : CompilerM.State} {ctx : CompilerM.Context}
    (h₀ : ToImpureOk decls s ctx)
    : LetsFresh s.ngen s.lctx := by
  intro y ⟨i, hi, hy⟩
  subst hy
  exact (h₀.lctxFresh i hi).1

/--
On the output of `toImpure`, `pushProj` establishes the facts that the passes before
`explicitBoxing` maintain.
-/
theorem ImpureOk.pushProj
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h₀ : ToImpureOk decls s ctx) (h : (pushProj 0).run decls ctx s = .ok (decls', s'))
    : ImpureOk ⟨false, false⟩ decls' s' := by
  have htc := h₀.typesClosed
  have hrel := pushProj_run_rel h h₀.wf htc
  have hex : ∀ d' ∈ decls', ∃ d ∈ decls, Rel true d d' := fun d' hd' => hrel.exists_of_mem_array hd'
  have hp :=
    pushProj_run_lctx h h₀.wf htc
      (fun d hd => (h₀.impureTypesKnown d hd).extraTypesClosed.2.1)
      h₀.letsFresh h₀.ngen
  have hsig : s'.impureSigs = s.impureSigs := by rw [hp.eq]
  have hrl : s'.resultLayouts = s.resultLayouts := by rw [hp.eq]
  have henv : s'.env = s.env := by rw [hp.eq]
  have hpre := pushProj_preRC h h₀.wf htc h₀.preRC
  have hsf₀ : ∀ d ∈ decls, Decl.SetsFollow d := fun d hd =>
    Decl.setsFollow_of_typed (h₀.typedInv d hd)
  exact {
    wf := decls_pushProj_wf h₀.wf htc hrel
    typed := by
      rw [CompilerM.StateModel.sigs_eq hsig hrl]
      exact pushProj_impureTypedInv rfl h h₀.wf htc h₀.preRC h₀.typedInv
    names := BoxingNamesFree.of_rel h₀.names hex
      (fun _ _ _ hr => hr.name_eq)
      (fun d _ hd hr _ hv _ hf => hr.refs (h₀.wf.decls d hd) (htc d hd) hv hf)
    vars := hp.disj
    lctx := fun d' hd' => hp.inl d' (Array.mem_toList_iff.2 hd')
    lctxTypes := hp.fr.types h₀.lctxTypes.typesClosed
    ngen := fun d' hd' =>
      NGenFresh.of_genRange h₀.ngen hp.ngle fun x hx =>
        .inr (hp.gen d' (Array.mem_toList_iff.2 hd') x hx)
    letsFresh :=
      letsFresh_step h₀.letsFresh
        (fun d hd => h₀.ngen d (Array.mem_toList_iff.1 hd))
        hp.ngle.1 hp.ngle.2
        fun x hx => hp.fr.lets x hx
    sigsKnown := fun d' hd' => by
      obtain ⟨d, hd, hr⟩ := hex d' hd'
      exact SigsKnown.of_rel
        (by unfold SigsKnown; cases hv : d.value with | code c => exact h₀.sigsKnown d hd c hv | extern => trivial)
        (fun _ h => by rwa [hsig])
        (fun _ hv _ hf => hr.refs (h₀.wf.decls d hd) (htc d hd) hv hf)
    saved := fun d' hd' => by
      obtain ⟨d, hd, hr⟩ := hex d' hd'
      exact ⟨
        d.toSignature,
        by rw [hsig, hr.name_eq]; exact h₀.saved d hd,
        hr.type_eq.symm,
        (Params.Renames.types_eq hr.params).symm
      ⟩
    sigImpureTypesKnown := by rw [hsig]; exact h₀.sigImpureTypesKnown
    builtinSigs := by rw [hsig]; exact h₀.builtinSigs
    builtinNames := fun d' hd' => by
      obtain ⟨d, hd, hr⟩ := hex d' hd'; rw [hr.name_eq]; exact h₀.builtinNames d hd
    ctorArity := fun d' hd' => by
      obtain ⟨d, hd, hr⟩ := hex d' hd'
      exact hr.ctorArity (h₀.wf.decls d hd) (htc d hd) (h₀.ctorArity d hd)
    reuseSizes := fun d' hd' => by
      have := hpre d' hd'
      rw [Decl.preRC_iff] at this
      unfold Decl.ReuseSizes
      rcases hv : d'.value with c | e <;> rw [hv] at this
      · exact Code.reuseSizes_of_letValuesNoMemory this.2
      · trivial
    resetsDead := fun d' hd' => Decl.resetsDead_of_preRC (hpre d' hd')
    impureTypesKnown := pushProj_impureTypesKnown h h₀.wf h₀.impureTypesKnown
    casesObj := pushProj_casesOk h h₀.wf htc h₀.casesObj
    builtinsExtern := by rw [henv]; exact h₀.builtinsExtern
    covered := fun d' hd' => by
      obtain ⟨d, hd, hr⟩ := hex d' hd'
      exact ⟨
        (Decl.ctorsCoveredR_iff_of_preRC (hpre d' hd')).2
          (hr.cover (h₀.wf.decls d hd) (htc d hd) (hsf₀ d hd) (h₀.ctorsCovered d hd)),
        Decl.reuseCovered_of_preRC (hpre d' hd')
      ⟩
    casesImpureTypesKnown := pushProj_casesTypes h h₀.wf htc h₀.casesImpureTypesKnown
  }

/-- `pushProj` keeps `ImpureOk ⟨false, false⟩` on code without reference counting instructions. -/
theorem ImpureOk.pushProj_of_impureOk
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h₀ : ImpureOk ⟨false, false⟩ decls s) (hpre₀ : ∀ d ∈ decls, Decl.PreRC d)
    (h : (LCNF.pushProj 0).run decls ctx s = .ok (decls', s'))
    : ImpureOk ⟨false, false⟩ decls' s' := by
  have htc := h₀.typesClosed
  have hrel := pushProj_run_rel h h₀.wf htc
  have hex : ∀ d' ∈ decls', ∃ d ∈ decls, Rel true d d' := fun d' hd' =>
    hrel.exists_of_mem_array hd'
  have hp :=
    pushProj_run_lctx h h₀.wf htc
      (fun d hd => (h₀.impureTypesKnown d hd).extraTypesClosed.2.1)
      h₀.letsFresh h₀.ngen
  have hsig : s'.impureSigs = s.impureSigs := by rw [hp.eq]
  have hrl : s'.resultLayouts = s.resultLayouts := by rw [hp.eq]
  have henv : s'.env = s.env := by rw [hp.eq]
  have hpre := pushProj_preRC h h₀.wf htc hpre₀
  have hsf₀ : ∀ d ∈ decls, Decl.SetsFollow d := h₀.setsFollow
  have htyped : ∀ d' ∈ decls', Decl.ImpureTypedInv ⟨false, false⟩ s'.sigs d' := by
    rw [CompilerM.StateModel.sigs_eq hsig hrl]
    exact pushProj_impureTypedInv rfl h h₀.wf htc hpre₀ h₀.typed
  refine ImpureOk.of_rel h₀ hex (fun _ _ _ hr => hr.name_eq)
    (fun d _ hd hr _ hv _ hf => hr.refs (h₀.wf.decls d hd) (htc d hd) hv hf) henv
    (fun f hf => by rwa [hsig]) (decls_pushProj_wf h₀.wf htc hrel) htyped hp.disj
    (fun d' hd' => hp.inl d' (Array.mem_toList_iff.2 hd')) (hp.fr.types h₀.lctxTypes)
    (fun d' hd' =>
      NGenFresh.of_genRange h₀.ngen hp.ngle fun x hx =>
        .inr (hp.gen d' (Array.mem_toList_iff.2 hd') x hx))
    (letsFresh_step h₀.letsFresh
      (fun d hd => h₀.ngen d (Array.mem_toList_iff.1 hd))
      hp.ngle.1 hp.ngle.2
      fun x hx => hp.fr.lets x hx)
    (fun d' hd' => ?_) (by rw [hsig]; exact h₀.sigImpureTypesKnown)
    (by rw [hsig]; exact h₀.builtinSigs)
    (fun d' hd' => by
      obtain ⟨d, hd, hr⟩ := hex d' hd'
      exact hr.ctorArity (h₀.wf.decls d hd) (htc d hd) (h₀.ctorArity d hd))
    (fun d' hd' => by
      have := hpre d' hd'
      rw [Decl.preRC_iff] at this
      unfold Decl.ReuseSizes
      rcases hv : d'.value with c | e <;> rw [hv] at this
      · exact Code.reuseSizes_of_letValuesNoMemory this.2
      · trivial)
    (fun d' hd' => Decl.resetsDead_of_preRC (hpre d' hd'))
    (pushProj_impureTypesKnown h h₀.wf h₀.impureTypesKnown) (pushProj_casesOk h h₀.wf htc h₀.casesObj)
    (fun d' hd' => by
      obtain ⟨d, hd, hr⟩ := hex d' hd'
      exact ⟨
        (Decl.ctorsCoveredR_iff_of_preRC (hpre d' hd')).2
          (hr.cover (h₀.wf.decls d hd) (htc d hd) (hsf₀ d hd)
            ((Decl.ctorsCoveredR_iff_of_preRC (hpre₀ d hd)).1 (h₀.covered d hd).1)),
        Decl.reuseCovered_of_preRC (hpre d' hd')
      ⟩)
    (pushProj_casesTypes h h₀.wf htc h₀.casesImpureTypesKnown)
  obtain ⟨d, hd, hr⟩ := hex d' hd'
  obtain ⟨sig, hs, hag⟩ := h₀.saved d hd
  refine ⟨sig, by rw [hsig, hr.name_eq]; exact hs, hag.1.trans hr.type_eq.symm, ?_⟩
  exact hag.2.trans (Params.Renames.types_eq hr.params).symm

end Lean.Compiler.LCNF.PushProjSpec
