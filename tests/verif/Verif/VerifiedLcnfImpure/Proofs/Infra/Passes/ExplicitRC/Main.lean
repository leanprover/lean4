module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CompilerM
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Basic
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Basic
public import Verif.VerifiedLcnfImpure.Passes.ExplicitRC
public import Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcPre
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.Defs
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Basic
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Decl
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Wf
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.InsOut

public section

namespace Lean.Compiler.LCNF

open Sem ExplicitRcModel
open Sem.Impure

private theorem declF_rcIns
    (sp : Name → Array (Param .impure)) (jpp : FVarId → Array (Param .impure))
    {decl : Decl .impure} {c : Code .impure}
    (hv : decl.value = .code c) (hsup : ExplicitRcModel.Code.RcSupported c)
    : ∃ c', (declF sp jpp decl).value = .code c' ∧ ExplicitRcModel.Code.RcIns c c' := ⟨
  _,
  by simp [declF, hv, DeclValue.mapCode],
  (rcPrefix_addDecForDeadParamsF
      (ExplicitRcModel.paramsCtx { resetTargets := collectResetTargets c } decl.params) decl.params
      (codeF sp jpp (ExplicitRcModel.paramsCtx { resetTargets := collectResetTargets c } decl.params) c).1
      (codeF sp jpp (ExplicitRcModel.paramsCtx { resetTargets := collectResetTargets c } decl.params) c).2).rcIns
    (codeF_rcIns sp jpp
      (ExplicitRcModel.paramsCtx { resetTargets := collectResetTargets c } decl.params) c hsup)
⟩

private theorem names_map
    (sp : Name → Array (Param .impure)) (jpp : FVarId → Array (Param .impure))
    (ds : Array (Decl .impure))
    : (ds.map (declF sp jpp)).toList.map (·.name) = ds.toList.map (·.name) := by
  simp [Array.toList_map, List.map_map, Function.comp_def, declF]

private theorem triples_map
    (sp : Name → Array (Param .impure)) (jpp : FVarId → Array (Param .impure))
    (ds : Array (Decl .impure))
    : (ds.map (declF sp jpp)).toList.map (fun d => (d.name, d.params, d.type))
      = ds.toList.map (fun d => (d.name, d.params, d.type)) := by
  simp [Array.toList_map, List.map_map, Function.comp_def, declF]

private theorem declF_extern
    (sp : Name → Array (Param .impure)) (jpp : FVarId → Array (Param .impure))
    {decl : Decl .impure} {e : ExternAttrData} (hv : decl.value = .extern e)
    : (declF sp jpp decl).value = .extern e := by
  simp [declF, hv, DeclValue.mapCode]

private theorem rcSupported_of_rcPre
    {S : Sigs} {decls : Array (Decl .impure)} (hpre : ∀ decl ∈ decls, Decl.RcPre S decl)
    : ∀ decl ∈ decls, ∀ code, decl.value = .code code → ExplicitRcModel.Code.RcSupported code := by
  intro decl hd code hv
  have := hpre decl hd
  unfold Decl.RcPre at this
  rw [hv] at this
  exact rcPre_supported this

private theorem jumpsIn_of_rcPre
    {S : Sigs} {decls : Array (Decl .impure)} (hpre : ∀ decl ∈ decls, Decl.RcPre S decl)
    : ∀ decl ∈ decls, ∀ code, decl.value = .code code →
      ExplicitRcModel.Code.JumpsIn (fun _ => False) code := by
  intro decl hd code hv
  have := hpre decl hd
  unfold Decl.RcPre at this
  rw [hv] at this
  exact ExplicitRcModel.Code.jumpsIn_congr (fun _ => by simp) code (rcPre_jumpsIn this)

/--
Each output declaration of `explicitRc` is an input declaration with `inc`s and `dec`s inserted
into its code (`Code.RcIns`), and the pass keeps the state up to `SRel`.
-/
private theorem explicitRc_run_rcIns
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (hrun : ExplicitRcSpec.Runs decls ctx s decls' s')
    (hpre : ∀ decl ∈ decls, Decl.RcPre s.sigs decl)
    (_hjps : ∀ decl ∈ decls, Decl.JpsInLCtx s.lctx decl)
    : SRel s s'
      ∧ ∀ d' ∈ decls', ∃ d ∈ decls, ∃ f : Code .impure → Code .impure,
        d' = { d with value := d.value.mapCode f }
          ∧ ∀ c, d.value = .code c → ExplicitRcModel.Code.RcIns c (f c) := by
  have hsup := rcSupported_of_rcPre hpre
  obtain ⟨s'', hrun', hS⟩ := explicitRc_run decls ctx s hsup (jumpsIn_of_rcPre hpre)
  unfold ExplicitRcSpec.Runs at hrun
  rw [hrun'] at hrun
  cases hrun
  refine ⟨hS, fun d' hd' => ?_⟩
  obtain ⟨d, hd, rfl⟩ := Array.mem_map.1 hd'
  exact ⟨
    d,
    hd,
    _,
    rfl,
    fun c hv =>
      (rcPrefix_addDecForDeadParamsF ..).rcIns
        (codeF_rcIns (sigP s.impureSigs) (jpP s.lctx) _ c (hsup d hd c hv))
  ⟩

theorem ExplicitRcModel.explicitRc_correct
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (hrun : ExplicitRcSpec.Runs decls ctx s decls' s') (hwf : Decls.WF decls)
    (hpre : ∀ decl ∈ decls, Decl.RcPre s.sigs decl)
    (_hjps : ∀ decl ∈ decls, Decl.JpsInLCtx s.lctx decl) (hsigs : BorrowedSigsAgree s.impureSigs)
    (hbrl : ∀ f fB, (f, fB) ∈ borrowedVariants → s.sigs.resultLayout fB = s.sigs.resultLayout f)
    (hbs : BuiltinSigsAgree s.impureSigs)
    : Decls.WF decls'
      ∧ decls'.toList.map (fun d => (d.name, d.params, d.type))
        = decls.toList.map (fun d => (d.name, d.params, d.type))
      ∧ StoreEq s s' ∧ (∀ decl ∈ decls', Decl.RcTyped s.sigs decl)
      ∧ (∀ decl ∈ decls',
        ERSpec.Decl.IncsPos decl ∧ ERSpec.Decl.ResetDecsOne decl ∧ ERSpec.Decl.TokOk decl)
      ∧ (∀ Δ, BorrowedContractsAgree Δ → ModuleOk s.sigs Δ decls → ModuleOk s.sigs Δ decls') := by
  have hsup := rcSupported_of_rcPre hpre
  obtain ⟨s'', hrun', hS⟩ := explicitRc_run decls ctx s hsup (jumpsIn_of_rcPre hpre)
  unfold ExplicitRcSpec.Runs at hrun
  rw [hrun'] at hrun
  cases hrun
  generalize hsp : sigP s.impureSigs = sp
  generalize hjp : jpP s.lctx = jpp
  have hSig : SigOk s.sigs sp := by
    subst hsp
    refine ⟨
      fun f ps hf => ?_,
      fun f fB hm ps hf => ?_,
      fun f fB hm => ?_,
      fun _ => rfl,
      hbs.builtinsAgree
    ⟩
    · simp only [Sigs.params, CompilerM.StateModel.sigs] at hf
      cases h1 : s.impureSigs[f]? with
      | none => simp [h1] at hf
      | some sg =>
        simp only [h1, Option.map_some, Option.some.injEq] at hf
        subst hf
        simp [sigP, h1]
    · obtain ⟨sig, sigB, h1, h2, -, h4⟩ := hsigs f fB hm
      simp only [Sigs.params, CompilerM.StateModel.sigs, h1, Option.map_some, Option.some.injEq] at hf
      subst hf
      exact ⟨sigB.params, by simp [Sigs.params, CompilerM.StateModel.sigs, h2], h4⟩
    · obtain ⟨sig, sigB, h1, h2, h3, -⟩ := hsigs f fB hm
      simp [Sigs.ret, CompilerM.StateModel.sigs, h1, h2, h3]
  have hmem : ∀ d' ∈ decls.map (declF sp jpp), ∃ d ∈ decls, d' = declF sp jpp d := by grind
  have hsigA : SigAgree s.sigs := by
    intro f fB hm
    obtain ⟨sig, sigB, h1, h2, -, h4⟩ := hsigs f fB hm
    refine ⟨hsigs.ret hm, hbrl f fB hm, fun psB hB => ?_⟩
    simp only [Sigs.params, CompilerM.StateModel.sigs, h2, Option.map_some, Option.some.injEq] at hB
    subst hB
    refine ⟨sig.params, by simp [Sigs.params, CompilerM.StateModel.sigs, h1], ?_⟩
    have := congrArg (List.map Prod.snd) h4
    simp only [List.map_map, Function.comp_def] at this
    exact this.symm
  have hrc
      : ∀ d ∈ decls, ∀ c,
        d.value = .code c
          → ∃ c', (declF sp jpp d).value = .code c' ∧ ExplicitRcModel.Code.RcIns c c' :=
    fun d hd c hv => declF_rcIns sp jpp hv (hsup d hd c hv)
  have hwp
      : ∀ d ∈ decls, ∀ Δ,
        BorrowedContractsAgree Δ
          → ∀ args t Q,
            Decl.wp s.sigs Δ d args t Q
              → Decl.wp s.sigs Δ (declF sp jpp d) args t Q := fun d hd Δ hΔ _ _ _ =>
    Decl.wp_of_body rfl rfl rfl
      (fun c hv =>
        have ⟨c', hv', hc⟩ := hrc d hd c hv
        ⟨c', hv', fun _ => ExplicitRcModel.Code.RcIns.impureWp hsigA hΔ hc⟩)
      (fun _ hv => declF_extern sp jpp hv)
      fun _ => id
  have htyped : ∀ d ∈ decls, Decl.RcTyped s.sigs (declF sp jpp d) := fun d hd =>
    decl_typed hSig (hpre d hd) (hwf.decls d hd)
  refine ⟨
    ⟨?_, fun d' hd' => ?_⟩,
    ?_,
    hS.1,
    fun d' hd' => ?_,
    fun d' hd' => ?_,
    fun Δ hΔ hm => ?_
  ⟩
  · exact (names_map sp jpp decls).symm ▸ hwf.namesNodup
  · obtain ⟨d, hd, rfl⟩ := hmem d' hd'
    obtain ⟨hu, -, hcw⟩ := hwf.decls d hd
    unfold Decl.UniqueBinders at hu
    unfold Decl.CasesWF Decl.AllH Decl.All at hcw
    cases hv : d.value with
    | extern e =>
      have hv' := declF_extern sp jpp hv
      rw [hv] at hu
      refine ⟨?_, ?_, ?_⟩
      · unfold Decl.UniqueBinders; rw [hv']; exact hu
      · exact (declF_out sp jpp (hpre d hd) (hwf.decls d hd).uniqueBinders
          (hwf.decls d hd).closed).1
      · unfold Decl.CasesWF Decl.AllH Decl.All; rw [hv']; trivial
    | code c =>
      obtain ⟨c', hv', hc⟩ := hrc d hd c hv
      rw [hv] at hu hcw
      refine ⟨?_, ?_, ?_⟩
      · unfold Decl.UniqueBinders
        rw [hv']
        dsimp only
        rw [ExplicitRcModel.Code.RcIns.binders hc]
        exact hu
      · exact (declF_out sp jpp (hpre d hd) (hwf.decls d hd).uniqueBinders
          (hwf.decls d hd).closed).1
      · unfold Decl.CasesWF Decl.AllH Decl.All
        rw [hv']
        exact ExplicitRcModel.Code.RcIns.casesWF hc hcw
  · exact triples_map sp jpp decls
  · obtain ⟨d, hd, rfl⟩ := hmem d' hd'
    exact htyped d hd
  · obtain ⟨d, hd, rfl⟩ := hmem d' hd'
    exact (declF_out sp jpp (hpre d hd) (hwf.decls d hd).uniqueBinders (hwf.decls d hd).closed).2
  · refine ⟨fun d' hd' args t Q hΔd => ?_, fun d' hd' => ?_⟩
    all_goals obtain ⟨d, hd, rfl⟩ := hmem d' hd'
    · exact hwp d hd Δ hΔ args t Q (hm.1 d hd args t Q hΔd)
    · exact hm.2 d hd

end Lean.Compiler.LCNF
