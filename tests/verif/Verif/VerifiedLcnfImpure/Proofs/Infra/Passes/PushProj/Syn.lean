module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.PushProj.Safe

/-!
Syntactic facts about the outputs of `pushProj`: they contain no instructions that only later passes
introduce (`Decl.PreRC`), and they keep the conditions on their `cases` (`Decl.CasesOk`,
`Decl.CasesImpureTypesKnown`) and their types (`Decl.ImpureTypesKnown`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.PushProjSpec

open Sem InternalizeSpec Refine

variable
  {H : Head → Prop} {sinkPaps : Bool} {d d' : Decl .impure} {occurrence : Nat}
  {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}

theorem Code.Renames.noRC (c₁ c₂ : Code .impure) (σ : Ren) (h : Code.Renames σ c₁ c₂)
    : Code.NoRC c₁ → Code.NoRC c₂ := by
  refine Code.Renames.all (fun σ c₁ c₂ h => ?_) c₁ c₂ σ h
  cases h using Code.Renames.induction <;> exact id

/-- A renaming preserves a condition on the `let` instructions that renaming a value preserves. -/
theorem Code.Renames.allH_let
    (hH : ∀ i, (∀ d, i ≠ .let d) → H i)
    (hlet : ∀ σ (d₁ d₂ : LetDecl .impure),
      d₂.type = d₁.type → d₂.value = LetValue.rename σ d₁.value → H (.let d₁) → H (.let d₂))
    (c₁ c₂ : Code .impure) (σ : Ren) (h : Code.Renames σ c₁ c₂)
    : Code.AllH H c₁ → Code.AllH H c₂ := by
  refine Code.Renames.all (fun σ c₁ c₂ h => ?_) c₁ c₂ σ h
  cases h using Code.Renames.induction with
  | let_ _ _ _ _ _ _ _ htype hv => exact hlet σ _ _ htype hv
  | _ => exact fun _ => hH _ (by simp [Code.head])

theorem Code.Renames.preRC
    (c₁ c₂ : Code .impure) (σ : Ren) (h : Code.Renames σ c₁ c₂) (hp : Code.PreRC c₁)
    : Code.PreRC c₂ := ⟨
  Code.Renames.noRC c₁ c₂ σ h hp.1,
  Code.Renames.allH_let
    (fun i hi => by cases i <;> first | trivial | exact (hi _ rfl).elim)
    (fun _ _ d₂ _ hv h => (hv ▸ LetValue.noMemory_rename.2 h : LetValue.NoMemory d₂.value))
    c₁ c₂ σ h hp.2
⟩

theorem Params.Renames.knownImpureTy
    {ps₁ ps₂ : List (Param .impure)}
    (h : Params.Renames ps₁ ps₂) (hk : ∀ p ∈ ps₁, KnownImpureTy p.type)
    : ∀ p ∈ ps₂, KnownImpureTy p.type := by
  intro p hp
  obtain ⟨p₁, hp₁, -, hpt, -⟩ := AlphaEqv.ListRel.exists_of_mem_right h hp
  rw [hpt]
  exact hk p₁ hp₁

theorem LetValue.impureTypesKnown_rename
    {σ : Ren} {v : LetValue .impure} (h : LetValue.ImpureTypesKnown v)
    : LetValue.ImpureTypesKnown (LetValue.rename σ v) := by
  cases v <;> simp_all [LetValue.ImpureTypesKnown, LetValue.rename]

theorem Code.Renames.impureTypesKnown (c₁ c₂ : Code .impure) (σ : Ren) (h : Code.Renames σ c₁ c₂)
    : Code.ImpureTypesKnown c₁ → Code.ImpureTypesKnown c₂ := by
  refine Code.Renames.all (fun σ c₁ c₂ h => ?_) c₁ c₂ σ h
  cases h using Code.Renames.induction with
  | let_ _ _ _ _ _ _ _ htype hv =>
    exact fun ht => ⟨htype ▸ ht.1, hv ▸ LetValue.impureTypesKnown_rename ht.2⟩
  | letValues _ _ _ _ _ _ _ _ _ _ hps =>
    exact Params.Renames.knownImpureTy hps
  | jp _ _ _ _ _ _ _ htype hps =>
    exact fun ht => ⟨htype ▸ ht.1, Params.Renames.knownImpureTy hps ht.2⟩
  | cases _ _ cs₂ _ _ hrt => exact fun ht => (hrt ▸ ht : KnownImpureTy cs₂.resultType)
  | _ => exact id

theorem LetValue.rename_eq_ctor
    {σ : Ren} {v : LetValue .impure} {info : CtorInfo} {as : Array (Arg .impure)} {h}
    (he : LetValue.rename σ v = .ctor info as h)
    : ∃ as', v = .ctor info as' h ∧ as'.size = as.size := by
  cases v <;> simp only [LetValue.rename, reduceCtorEq] at he
  simp only [LetValue.ctor.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨_, rfl, by simp⟩

/-- `pushProj` preserves a condition on the instructions that renamings preserve. -/
theorem Rel.allH
    (hren : ∀ c₁ c₂ σ, Code.Renames σ c₁ c₂ → Code.AllH H c₁ → Code.AllH H c₂) (hwf : Decl.WF d)
    (htc : Decl.TypesClosed d) (hr : Rel sinkPaps d d') (hc : Decl.AllH H d)
    : Decl.AllH H d' := by
  unfold Decl.AllH Decl.All at *
  rcases hv : d.value with c | e
  · rw [hv] at hc
    obtain ⟨c', hv', hr'⟩ := hr.code (Decl.value_pushProj_code hv)
    rw [hv']
    exact hren _ _ _ hr'
      ((Code.pushProj_preserves (sinkPaps := sinkPaps) (hwf.hygienic hv) (htc.code hv)).allH _ hc)
  · rw [hr.extern (Decl.value_pushProj_extern hv)]; trivial

theorem Rel.impureTypesKnown (hwf : Decl.WF d) (hr : Rel sinkPaps d d') (ht : Decl.ImpureTypesKnown d)
    : Decl.ImpureTypesKnown d' := by
  have htype : d'.type = d.type := by
    have := congrArg (·.type) hr.eq; simpa [Decl.pushProj] using this
  exact ⟨
    htype ▸ ht.1,
    Params.Renames.knownImpureTy hr.params ht.2.1,
    hr.allH Code.Renames.impureTypesKnown hwf ht.typesClosed ht.2.2
  ⟩

theorem Rel.ctorArity (hwf : Decl.WF d) (htc : Decl.TypesClosed d) (hr : Rel sinkPaps d d')
    : Decl.CtorArity d → Decl.CtorArity d' :=
  hr.allH
    (Code.Renames.allH_let
      (fun i hi => by cases i <;> first | trivial | exact (hi _ rfl).elim)
      fun σ d₁ d₂ _ hv h info as hh he => by
        obtain ⟨as', he', hs⟩ := LetValue.rename_eq_ctor (hv ▸ he)
        exact hs ▸ h info as' hh he')
    hwf htc

theorem Rel.preRC (hwf : Decl.WF d) (htc : Decl.TypesClosed d) (hr : Rel sinkPaps d d') (hp : Decl.PreRC d)
    : Decl.PreRC d' := by
  rw [Decl.preRC_iff] at hp ⊢
  rcases hv : d.value with c | e
  · rw [hv] at hp
    obtain ⟨c', hv', hr'⟩ := hr.code (Decl.value_pushProj_code hv)
    rw [hv']
    have := (Code.pushProj_preserves (sinkPaps := sinkPaps) (hwf.hygienic hv) (htc.code hv)).preRC hp
    exact Code.Renames.preRC _ _ _ hr' this
  · rw [hr.extern (Decl.value_pushProj_extern hv)]; trivial

/--
`pushProj` preserves a condition on the `cases` instructions that does not depend on the
discriminant.
-/
theorem Rel.allH_cases
    (hH : ∀ i, (∀ tn rt d cs, i ≠ .cases tn rt d cs) → H i)
    (hd : ∀ tn rt d d' cs, H (.cases tn rt d cs) → H (.cases tn rt d' cs)) (hwf : Decl.WF d)
    (htc : Decl.TypesClosed d) (hr : Rel sinkPaps d d')
    : Decl.AllH H d → Decl.AllH H d' :=
  hr.allH (Code.Renames.allH_cases hH hd) hwf htc

theorem Rel.casesOk
    (hwf : Decl.WF d) (htc : Decl.TypesClosed d) (hr : Rel sinkPaps d d') {Q : Name → CtorInfo → Prop}
    : Decl.CasesOk Q d → Decl.CasesOk Q d' :=
  hr.allH_cases
    (fun i hi => by cases i <;> first | trivial | exact (hi _ _ _ _ rfl).elim)
    (fun _ _ _ _ _ => id)
    hwf htc

theorem Rel.casesTypes (hwf : Decl.WF d) (htc : Decl.TypesClosed d) (hr : Rel sinkPaps d d')
    : Decl.CasesImpureTypesKnown d → Decl.CasesImpureTypesKnown d' :=
  hr.allH_cases
    (fun i hi => by cases i <;> first | trivial | exact (hi _ _ _ _ rfl).elim)
    (fun _ _ _ _ _ => id)
    hwf htc

/-- The outputs of `pushProj` have no instructions that only later passes introduce. -/
theorem pushProj_preRC
    (h : (pushProj occurrence).run decls ctx s = .ok (decls', s')) (hwf : Decls.WF decls)
    (htc : ∀ decl ∈ decls, Decl.TypesClosed decl) (hp : ∀ decl ∈ decls, Decl.PreRC decl)
    : ∀ decl ∈ decls', Decl.PreRC decl := by
  intro d' hd'
  obtain ⟨d, hd, hr⟩ := (pushProj_run_rel h hwf htc).exists_of_mem_array hd'
  exact hr.preRC (hwf.decls d hd) (htc d hd) (hp d hd)

theorem pushProj_casesOk
    (h : (pushProj occurrence).run decls ctx s = .ok (decls', s')) (hwf : Decls.WF decls)
    (htc : ∀ decl ∈ decls, Decl.TypesClosed decl)
    {Q : Name → CtorInfo → Prop} (hc : ∀ decl ∈ decls, Decl.CasesOk Q decl)
    : ∀ decl ∈ decls', Decl.CasesOk Q decl := by
  intro d' hd'
  obtain ⟨d, hd, hr⟩ := (pushProj_run_rel h hwf htc).exists_of_mem_array hd'
  exact hr.casesOk (hwf.decls d hd) (htc d hd) (hc d hd)

theorem pushProj_impureTypesKnown
    (h : (pushProj occurrence).run decls ctx s = .ok (decls', s')) (hwf : Decls.WF decls)
    (ht : ∀ decl ∈ decls, Decl.ImpureTypesKnown decl)
    : ∀ decl ∈ decls', Decl.ImpureTypesKnown decl := by
  intro d' hd'
  obtain ⟨d, hd, hr⟩ :=
    (pushProj_run_rel h hwf fun d hd => (ht d hd).typesClosed).exists_of_mem_array hd'
  exact hr.impureTypesKnown (hwf.decls d hd) (ht d hd)

theorem pushProj_casesTypes
    (h : (pushProj occurrence).run decls ctx s = .ok (decls', s')) (hwf : Decls.WF decls)
    (htc : ∀ decl ∈ decls, Decl.TypesClosed decl)
    (hc : ∀ decl ∈ decls, Decl.CasesImpureTypesKnown decl)
    : ∀ decl ∈ decls', Decl.CasesImpureTypesKnown decl := by
  intro d' hd'
  obtain ⟨d, hd, hr⟩ := (pushProj_run_rel h hwf htc).exists_of_mem_array hd'
  exact hr.casesTypes (hwf.decls d hd) (htc d hd) (hc d hd)

end Lean.Compiler.LCNF.PushProjSpec
