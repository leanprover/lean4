module

public import Verif.VerifiedLcnfImpure.Proofs.Statements.Pipeline
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Builtins
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.UnboxResults
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.PushProj
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ElimDead
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.SimpCase
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.InferBorrow
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.CoalesceRC
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.SimpleGround
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.Visibility
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.Toposort
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.Pipeline.Frame
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.Pipeline.Bounds
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.DecsDead
public import Verif.VerifiedLcnfImpure.Proofs.Infra.AdequacyTok.Main
import all Verif.VerifiedLcnfImpure.Proofs.Statements.Pipeline
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Basic
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Basic
import all Verif.VerifiedLcnfImpure.Passes.ExplicitBoxing
import all Verif.VerifiedLcnfImpure.Passes.ExplicitRC
import all Lean.Compiler.LCNF.Basic

/-!
The proof infrastructure of the end-to-end theorem about the impure passes (`impurePipeline`,
`Proofs/Statements/EndToEnd.lean`): `impurePipeline_runs` splits a successful run of the pipeline
into successful runs of its passes, `front_chain` chains the passes up to `explicitRc`, `rc_chain`
the passes up to `coalesceRC` (lifting to the Heap level with `rc_adequate`, `Heap.ModuleOk.withBuiltins`,
and `CoalesceRC`'s heap-level array-exchange proof), and `after_rc` the passes after it.
-/

@[expose] public section

namespace Lean.Compiler.LCNF

open Sem ExplicitBoxingSpec

theorem boxingContracts_congr
    {env : Environment} {s s' : CompilerM.State} (h : s'.sigs = s.sigs)
    : boxingContracts env s' = boxingContracts env s := by
  funext; simp only [boxingContracts, h]

/-- A successful run of `impurePipeline` consists of successful runs of its passes. -/
theorem impurePipeline_runs
    {d₀ d' : Array (Decl .impure)} {s₀ s' : CompilerM.State} {c : CompilerM.Context}
    (h : impurePipeline d₀ c s₀ = .ok (d', s'))
    : ∃ (d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ d₉ d₁₀ d₁₁ d₁₂ d₁₃ : Array (Decl .impure))
        (s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃ : CompilerM.State),
      unboxResults.run d₀ c s₀ = .ok (d₁, s₁) ∧ (pushProj 0).run d₁ c s₁ = .ok (d₂, s₂)
        ∧ insertResetReuse.run d₂ c s₂ = .ok (d₃, s₃)
        ∧ (elimDeadVars (phase := .impure) (occurrence := 0)).run d₃ c s₃ = .ok (d₄, s₄)
        ∧ simpCase.run d₄ c s₄ = .ok (d₅, s₅) ∧ inferBorrow.run d₅ c s₅ = .ok (d₆, s₆)
        ∧ ExplicitBoxingSpec.Runs d₆ c s₆ d₇ s₇ ∧ ExplicitRcSpec.Runs d₇ c s₇ d₈ s₈
        ∧ expandResetReuse.run d₈ c s₈ = .ok (d₉, s₉) ∧ coalesceRC.run d₉ c s₉ = .ok (d₁₀, s₁₀)
        ∧ (pushProj 1).run d₁₀ c s₁₀ = .ok (d₁₁, s₁₁)
        ∧ detectSimpleGround.run d₁₁ c s₁₁ = .ok (d₁₂, s₁₂)
        ∧ (inferVisibility .impure).run d₁₂ c s₁₂ = .ok (d₁₃, s₁₃)
        ∧ toposortPass.run d₁₃ c s₁₃ = .ok (d', s') := by
  unfold impurePipeline at h
  obtain ⟨_, _, r₁, h⟩ := CompilerM.bind_eq_ok h
  obtain ⟨_, _, r₂, h⟩ := CompilerM.bind_eq_ok h
  obtain ⟨_, _, r₃, h⟩ := CompilerM.bind_eq_ok h
  obtain ⟨_, _, r₄, h⟩ := CompilerM.bind_eq_ok h
  obtain ⟨_, _, r₅, h⟩ := CompilerM.bind_eq_ok h
  obtain ⟨_, _, r₆, h⟩ := CompilerM.bind_eq_ok h
  obtain ⟨_, _, r₇, h⟩ := CompilerM.bind_eq_ok h
  obtain ⟨_, _, r₈, h⟩ := CompilerM.bind_eq_ok h
  obtain ⟨_, _, r₉, h⟩ := CompilerM.bind_eq_ok h
  obtain ⟨_, _, r₁₀, h⟩ := CompilerM.bind_eq_ok h
  obtain ⟨_, _, r₁₁, h⟩ := CompilerM.bind_eq_ok h
  obtain ⟨_, _, r₁₂, h⟩ := CompilerM.bind_eq_ok h
  obtain ⟨_, _, r₁₃, r₁₄⟩ := CompilerM.bind_eq_ok h
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    r₁, r₂, r₃, r₄, r₅, r₆, r₇, r₈, r₉, r₁₀, r₁₁, r₁₂, r₁₃, r₁₄⟩

private theorem builtinSigsAgree_isSome
    {sigs : Std.HashMap Name (Signature .impure)} (h : BuiltinSigsAgree sigs)
    {f : Name} (hf : f ∈ builtinNames) : (sigs[f]?).isSome := by
  obtain ⟨b, hb, hf⟩ := List.mem_flatMap.1 hf
  obtain ⟨sig, hs, -⟩ := h b hb f hf
  simp [hs]

private theorem sigsKept_mem_name
    {d d' : Array (Decl .impure)} (h : SigsKept d d') {x' : Decl .impure} (hx' : x' ∈ d')
    : ∃ x ∈ d, x.name = x'.name := by
  have hm : (x'.name, x'.params, x'.type) ∈ d.toList.map (fun x => (x.name, x.params, x.type)) := by
    rw [← h.sigs]
    exact List.mem_map_of_mem (Array.mem_toList_iff.2 hx')
  obtain ⟨x, hx, he⟩ := List.mem_map.1 hm
  exact ⟨x, Array.mem_toList_iff.1 hx, (Prod.mk.inj he).1⟩

/--
The facts that the passes from the output `d₀` of `toImpure` in the state `s₀` establish about their
output `d` in the state `s`, for the auxiliary declarations `auxs` of `explicitBoxing`.
-/
structure ChainOut
    (d₀ : Array (Decl .impure)) (s₀ : CompilerM.State) (auxs : List (List (Decl .impure)))
    (d : Array (Decl .impure)) (s : CompilerM.State)
    : Prop where
  auxNames
    : ∀ a ∈ auxs.flatten,
      s.impureDecls[a.name]? = some a ∧ (∃ x ∈ d, x.name = a.name)
        ∧ ∃ src ∈ d₀, ∃ i, a.name = src.name ++ (`_boxed_const).appendIndexAfter i
  wf : Decls.WF d
  impureTypesKnown : ∀ x ∈ d, Decl.ImpureTypesKnown x
  builtinSigs : BuiltinSigsAgree s.impureSigs
  noBuiltins : ∀ x ∈ d, x.name ∉ builtinNames
  auxNoBuiltins : ∀ a ∈ auxs.flatten, a.name ∉ builtinNames
  resultLayoutsOk : s.sigs.ResultLayoutsOk
  builtinResultLayouts : ∀ f ∈ builtinNames, s.resultLayouts[f]? = none
  indicesInBounds : ∀ x ∈ d, Decl.IndicesInBounds x
  resetsInBounds : ∀ x ∈ d, Decl.ResetsInBounds x
  decsDead : ∀ x ∈ d, CoalSpec.Decl.DecsDead x
  rcSide : ∀ consts, ConstsOk d₀ s₀ auxs consts → RcSide s.sigs consts d
  refines
    : ∀ Δ,
      ModuleAssumptions s₀.env s.sigs s₀.auxDeclCache (Impure.Env.withBuiltins Δ) s₀.sigs
        → Impure.ModuleOk (s₀.sigs) (Impure.Env.withBuiltins Δ) d₀
        → Impure.ModuleOk s.sigs (boxingContracts s₀.env s auxs (Impure.Env.withBuiltins Δ)) d

/-- The passes from the output of `toImpure` to the output of `explicitRc`. -/
private theorem front_chain
    {d₀ d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ : Array (Decl .impure)}
    {s₀ s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ : CompilerM.State} {c : CompilerM.Context}
    (h₀ : ToImpureOk d₀ s₀ c) (r₁ : unboxResults.run d₀ c s₀ = .ok (d₁, s₁))
    (r₂ : (pushProj 0).run d₁ c s₁ = .ok (d₂, s₂))
    (r₃ : insertResetReuse.run d₂ c s₂ = .ok (d₃, s₃))
    (r₄ : (elimDeadVars (phase := .impure) (occurrence := 0)).run d₃ c s₃ = .ok (d₄, s₄))
    (r₅ : simpCase.run d₄ c s₄ = .ok (d₅, s₅)) (r₆ : inferBorrow.run d₅ c s₅ = .ok (d₆, s₆))
    (r₇ : ExplicitBoxingSpec.Runs d₆ c s₆ d₇ s₇) (r₈ : ExplicitRcSpec.Runs d₇ c s₇ d₈ s₈)
    : ∃ auxs,
      ChainOut d₀ s₀ auxs d₈ s₈ ∧ ExpandInputOk d₈ s₈
        ∧ ∀ decl ∈ d₈, Decl.RcTyped s₈.sigs decl := by
  obtain ⟨ok₁, rc₁, f₁, p₁⟩ := unboxResults_correct r₁ h₀
  obtain ⟨ok₂, rc₂, f₂, p₂⟩ := pushProj_correct_of_impureOk r₂ ok₁ rc₁
  obtain ⟨ok₃, f₃, p₃⟩ := insertResetReuse_correct r₃ ok₂ rc₂
  obtain ⟨ok₄, f₄, p₄⟩ := elimDeadVars_correct r₄ ok₃
  obtain ⟨ok₅, f₅, p₅⟩ := simpCase_correct r₅ ok₄
  obtain ⟨ok₆, f₆, p₆⟩ := inferBorrow_correct r₆ ok₅ h₀.phase
  have f := f₁.trans (f₂.trans (f₃.trans (f₄.trans (f₅.trans f₆))))
  have hnl : ∀ g ps, s₀.sigs.params g = some ps → ps.isEmpty → s₀.sigs.resultLayout g = none := by
    intro g ps hg hemp
    simp only [Sigs.params, Sigs.resultLayout, CompilerM.StateModel.sigs] at hg ⊢
    cases hs : s₀.impureSigs[g]? with
    | none => simp
    | some sig =>
      simp only [hs, Option.map_some, Option.some.injEq] at hg
      simp [h₀.nullaryResultLayout g sig hs (hg ▸ hemp)]
  have p : Impure.Refines s₀.sigs (Impure.Env.NullaryTotal s₀.sigs) d₀ d₆ := by
    have T
        : ∀ {d d' : Array (Decl .impure)},
          Impure.Refines s₀.sigs (fun _ => True) d d'
            → Impure.Refines s₀.sigs (Impure.Env.NullaryTotal s₀.sigs) d d' :=
      fun h => h.mono fun _ _ => trivial
    exact (T p₁).trans ((T (p₂ _)).trans ((T (p₃ _)).trans ((p₄ _ hnl).trans
      ((T (p₅ _)).trans (T (p₆ _))))))
  obtain ⟨auxs, out, b₁⟩ := explicitBoxing_correct r₇ ok₆ (h₀.boxingEnv f ok₆)
  have o₈ := explicitRc_correct r₈ out.toRcInputOk
  rw [f.env, f.cache] at b₁
  have hS := o₈.store.2.1
  have hS₈ := o₈.store.sigs_eq
  have hte := sameTypes_of_sigTypes f.sigTypes f.resultLayouts
  have hrl : s₈.resultLayouts = s₀.resultLayouts :=
    o₈.store.2.2.2.2.trans (out.resultLayouts.trans f.resultLayouts)
  have hbrl : ∀ g ∈ builtinNames, s₈.resultLayouts[g]? = none := fun g hg => by
    rw [hrl]
    cases hr : s₀.resultLayouts[g]? with
    | none => rfl
    | some rl => exact absurd hg (h₀.resultLayoutsOk g rl hr).2.1
  have hauxNoB : ∀ a ∈ auxs.flatten, a.name ∉ builtinNames := fun a ha hmem => by
    obtain ⟨-, src, hsrc, i, hn⟩ := out.auxNames a ha
    obtain ⟨src₀, hsrc₀, hn₀⟩ :=
      (mem_names_iff f.names src.name).1 ⟨src, Array.mem_toList_iff.1 hsrc, rfl⟩
    have hnone := (h₀.unsaved src₀ hsrc₀).2 i
    have hsome := builtinSigsAgree_isSome h₀.builtinSigs hmem
    rw [hn, ← hn₀, hnone] at hsome
    cases hsome
  have hnoB₇ : ∀ x ∈ d₇, x.name ∉ builtinNames := fun x hx hmem => by
    rcases out.declOrigin x hx with ⟨y, hy, he⟩ | ⟨y, hy, he⟩ | ⟨a, ha, he⟩
    · obtain ⟨src₀, hsrc₀, hn₀⟩ := (mem_names_iff f.names y.name).1 ⟨y, hy, rfl⟩
      exact h₀.builtinNames src₀ hsrc₀ (hn₀ ▸ he ▸ hmem)
    · obtain ⟨src₀, hsrc₀, hn₀⟩ := (mem_names_iff f.names y.name).1 ⟨y, hy, rfl⟩
      have hnone := (h₀.unsaved src₀ hsrc₀).1
      have hsome := builtinSigsAgree_isSome h₀.builtinSigs hmem
      rw [he, ← hn₀, hnone] at hsome
      cases hsome
    · exact hauxNoB a ha (he ▸ hmem)
  have hnoB₈ : ∀ x ∈ d₈, x.name ∉ builtinNames := fun x hx => by
    obtain ⟨y, hy, he⟩ := sigsKept_mem_name o₈.sigsKept hx
    exact he ▸ hnoB₇ y hy
  have hrb₆ :=
    inferBorrow_allH (fun _ _ _ _ _ _ _ => trivial) r₆ ok₅
      (simpCase_allH (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) r₅
        (elimDeadVars_allH r₄ (insertResetReuse_resetsInBounds r₃ ok₂ rc₂ ok₃)))
  refine ⟨
    auxs,
    ⟨fun a ha => ?_, o₈.wf, o₈.expandInput.impureTypesKnown, hS ▸ out.builtinSigs, hnoB₈, hauxNoB,
      CompilerM.State.resultLayoutsOk (fun g sig hs hemp => ?_) hbrl, hbrl,
      explicitRc_indicesInBounds r₈ out.toRcInputOk out.indicesInBounds,
      explicitRc_resetsInBounds r₈ out.toRcInputOk (out.resetsInBounds hrb₆),
      explicitRc_decsDead r₈ out.toRcInputOk,
      fun consts hside => ?_, ?_⟩,
    o₈.expandInput,
    hS₈ ▸ o₈.typed
  ⟩
  · obtain ⟨ha₇, src, hsrc, i, hn⟩ := out.auxNames a ha
    obtain ⟨src₀, hsrc₀, hn₀⟩ :=
      (mem_names_iff f.names src.name).1 ⟨src, Array.mem_toList_iff.1 hsrc, rfl⟩
    exact ⟨
      o₈.store.2.2.1 ▸ out.auxSaved a ha,
      o₈.sigsKept.exists_name (Array.mem_toList_iff.1 ha₇),
      src₀,
      hsrc₀,
      i,
      hn₀ ▸ hn
    ⟩
  · rw [hS] at hs
    rw [o₈.store.2.2.2.2, out.resultLayouts]
    exact out.nullaryResultLayout g sig hs hemp
  · rw [hS₈]
    refine ⟨
      o₈.sigsKept.agrees out.agrees,
      fun x hx hc => ?_,
      fun c hc => ?_,
      fun x hx c hv => (o₈.nullaryIn x hx c hv).nullaryOk
    ⟩
    · obtain ⟨y, hy, he, hc⟩ := o₈.sigsKept.consts x hx hc
      rcases out.consts y hy hc with ⟨z, hz, he', hc⟩ | ⟨a, ha, he'⟩
      · obtain ⟨w, hw, he'', hc⟩ := f.consts z hz hc
        exact he ▸ he' ▸ he'' ▸ hside.constsIn w hw hc
      · exact he ▸ he' ▸ hside.auxConsts a ha
    · exact out.params c ((hside.constParams c hc).imp_left hte.params_empty)
  · rw [hS₈, boxingContracts_congr hS₈]
    intro Δ hA hp
    obtain ⟨hbc, hp₇⟩ :=
      b₁ (Impure.Env.withBuiltins Δ) (hA.of_sameTypes hte)
        (Impure.Env.withBuiltins_borrowedVariants Δ)
        (Impure.ModuleOk.of_typesEq hte (p.plain _ hA.nullaryTotal hp))
    exact o₈.refines.plain _ hbc hp₇

/--
The passes up to `coalesceRC`: `front_chain`, then `expandResetReuse` and `coalesceRC`.
Lifts from the Impure-level semantics through `rc_adequate`, `Heap.ModuleOk.withBuiltins`, and
`CoalesceRC`'s heap-level refinement to `Heap.ModuleOk` on `d₁₀`.
-/
theorem rc_chain
    {d₀ d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ d₉ d₁₀ : Array (Decl .impure)}
    {s₀ s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ : CompilerM.State} {c : CompilerM.Context}
    (h₀ : ToImpureOk d₀ s₀ c) (r₁ : unboxResults.run d₀ c s₀ = .ok (d₁, s₁))
    (r₂ : (pushProj 0).run d₁ c s₁ = .ok (d₂, s₂))
    (r₃ : insertResetReuse.run d₂ c s₂ = .ok (d₃, s₃))
    (r₄ : (elimDeadVars (phase := .impure) (occurrence := 0)).run d₃ c s₃ = .ok (d₄, s₄))
    (r₅ : simpCase.run d₄ c s₄ = .ok (d₅, s₅)) (r₆ : inferBorrow.run d₅ c s₅ = .ok (d₆, s₆))
    (r₇ : ExplicitBoxingSpec.Runs d₆ c s₆ d₇ s₇) (r₈ : ExplicitRcSpec.Runs d₇ c s₇ d₈ s₈)
    (r₉ : expandResetReuse.run d₈ c s₈ = .ok (d₉, s₉))
    (r₁₀ : coalesceRC.run d₉ c s₉ = .ok (d₁₀, s₁₀))
    : ∃ auxs,
      (∀ a ∈ auxs.flatten,
          s₁₀.impureDecls[a.name]? = some a ∧ (∃ x ∈ d₁₀, x.name = a.name)
            ∧ ∃ src ∈ d₀, ∃ i, a.name = src.name ++ (`_boxed_const).appendIndexAfter i)
        ∧ Decls.WF d₁₀
        ∧ (∀ x ∈ d₁₀, Decl.ImpureTypesKnown x)
        ∧ ∀ Δ consts G,
          let Δb := Impure.Env.withBuiltins Δ
          ModuleAssumptions s₀.env s₁₀.sigs s₀.auxDeclCache Δb s₀.sigs
            → ConstsOk d₀ s₀ auxs consts
            → Impure.Env.AdmitsConsts (boxingContracts s₀.env s₁₀ auxs Δb) consts G
            → Impure.ModuleOk s₀.sigs Δb d₀
            → Heap.ModuleOk s₁₀.sigs
              (Heap.Env.withBuiltins
                (Heap.ofImpure s₁₀.sigs consts G consts (boxingContracts s₀.env s₁₀ auxs Δb)))
              d₁₀ := by
  obtain ⟨auxs, ch, in₈, ht₈⟩ := front_chain h₀ r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈
  have o₉ := expandResetReuse_correct r₉ ch.wf in₈ ht₈
  obtain ⟨d_coal, o₁₀⟩ :=
    coalesceRC_correct r₁₀ o₉.wf o₉.impureTypesKnown
      (expandResetReuse_indicesInBounds r₉ ch.wf in₈ ch.indicesInBounds ch.resetsInBounds)
      (expandResetReuse_decsDead r₉ ch.wf in₈ ch.decsDead) (o₉.store.sigs_eq ▸ o₉.typed)
      (expandResetReuse_ngen r₉ ch.wf in₈)
  have st := o₉.store.trans o₁₀.store
  have hBS₉ : BuiltinSigsAgree s₉.impureSigs := o₉.store.2.1 ▸ ch.builtinSigs
  have hBRL₉ : ∀ f ∈ builtinNames, s₉.resultLayouts[f]? = none := o₉.store.2.2.2.2 ▸ ch.builtinResultLayouts
  have hnoB₉ : ∀ x ∈ d₉, x.name ∉ builtinNames := fun x hx => by
    obtain ⟨y, hy, he⟩ := sigsKept_mem_name o₉.sigsKept hx
    exact he ▸ ch.noBuiltins y hy
  have hnoB_coal : ∀ x ∈ d_coal, x.name ∉ builtinNames := fun x hx => by
    obtain ⟨y, hy, he⟩ := sigsKept_mem_name o₁₀.coal_sigsKept hx
    exact he ▸ hnoB₉ y hy
  refine ⟨auxs, fun a ha => ?_, o₁₀.wf, o₁₀.impureTypesKnown, fun Δ consts G hA hc hG hp => ?_⟩
  · obtain ⟨hs, ⟨x, hx, hn⟩, hsrc⟩ := ch.auxNames a ha
    obtain ⟨x₉, hx₉, hn₉⟩ := o₉.sigsKept.exists_name hx
    obtain ⟨x₁₀, hx₁₀, hn₁₀⟩ := o₁₀.names x₉ hx₉
    exact ⟨st.2.2.1 ▸ hs, ⟨x₁₀, hx₁₀, hn₁₀.trans (hn₉.trans hn)⟩, hsrc⟩
  · rw [boxingContracts_congr o₁₀.store.sigs_eq] at hG ⊢
    rw [o₁₀.store.sigs_eq] at hA ⊢
    have hSide_coal : RcSide s₉.sigs consts d_coal := by
      have hSide₉ : RcSide s₉.sigs consts d₉ := by
        rw [o₉.store.sigs_eq]
        exact (ch.rcSide consts hc).of_kept o₉.sigsKept o₉.nullaryIn
      exact hSide₉.of_kept o₁₀.coal_sigsKept o₁₀.coal_nullaryIn
    have hImpure_coal
        : Impure.ModuleOk s₉.sigs (boxingContracts s₀.env s₉ auxs (Impure.Env.withBuiltins Δ))
          d_coal := by
      rw [o₉.store.sigs_eq] at hA
      have hImpure₉ := (o₉.refines _).plain _ trivial (ch.refines Δ hA hp)
      rw [← boxingContracts_congr o₉.store.sigs_eq, ← o₉.store.sigs_eq] at hImpure₉
      exact o₁₀.coal_impureOk _ hImpure₉
    have hHeap_coal :=
      rc_adequate hSide_coal.agrees hSide_coal.constsIn hSide_coal.constParams
        (o₉.store.sigs_eq ▸ ch.resultLayoutsOk) o₁₀.coal_typed
        (fun d hd => (o₁₀.coal_wf.decls d hd).1) hSide_coal.nullary hG hImpure_coal
    exact o₁₀.heapOk hBS₉ hBRL₉ _ (heapSpecMono_ofImpure _)
      (Heap.ModuleOk.withBuiltins hBS₉ hBRL₉ hnoB_coal ch.auxNoBuiltins hHeap_coal)

/--
The passes after `coalesceRC` keep the signatures, the impure declarations and the names of the
declarations, and the output refines the input at the Heap level.
-/
theorem after_rc
    {d₉ d₁₀ d₁₁ d₁₂ d' : Array (Decl .impure)} {s₉ s₁₀ s₁₁ s₁₂ s' : CompilerM.State}
    {c : CompilerM.Context} (hwf : Decls.WF d₉) (htk : ∀ x ∈ d₉, Decl.ImpureTypesKnown x)
    (r₁₀ : (pushProj 1).run d₉ c s₉ = .ok (d₁₀, s₁₀))
    (r₁₁ : detectSimpleGround.run d₁₀ c s₁₀ = .ok (d₁₁, s₁₁))
    (r₁₂ : (inferVisibility .impure).run d₁₁ c s₁₁ = .ok (d₁₂, s₁₂))
    (r₁₃ : toposortPass.run d₁₂ c s₁₂ = .ok (d', s'))
    : s'.sigs = s₉.sigs ∧ s'.impureDecls = s₉.impureDecls
      ∧ (∀ x ∈ d₉, ∃ x' ∈ d', x'.name = x.name) ∧ Heap.Refines d₉ d' := by
  obtain ⟨w₁₀, st₁₀, n₁₀, h₁₀⟩ := pushProj_correct_heap (by decide) r₁₀ hwf htk
  obtain ⟨rfl, e₁₁⟩ := detectSimpleGround_correct r₁₁
  obtain ⟨rfl, e₁₂⟩ := inferVisibility_correct r₁₂
  obtain ⟨-, rfl, hp, -, h₁₃⟩ := toposort_correct r₁₃ w₁₀
  rw [e₁₂, e₁₁]
  refine ⟨st₁₀.sigs_eq, st₁₀.2.2.1, fun x hx => ?_, h₁₀.trans h₁₃⟩
  have hm := List.mem_map_of_mem (f := fun x : Decl .impure => x.name) (Array.mem_toList_iff.2 hx)
  rw [← n₁₀] at hm
  obtain ⟨y, hy, hn⟩ := List.mem_map.1 hm
  exact ⟨y, Array.mem_toList_iff.1 (hp.mem_iff.2 hy), hn⟩

end Lean.Compiler.LCNF
