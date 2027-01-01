module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.SimpCase.WF
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.WpAlphaEqv
import all Lean.Compiler.LCNF.Basic
import all Verif.VerifiedLcnfImpure.Passes.SimpCase
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.SimpCase.Spec

/-!
The pure specification of `simpCase` refines the Impure-level semantics on well-formed code.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.SimpCaseSpec

open Sem
open Sem.Impure

theorem mem_addDefaultAlt_ctor
    {alts : Array (Alt .impure)} {info : CtorInfo} {k : Code .impure} {h : Purity.impure = .impure}
    (hm : Alt.ctorAlt info k h ∈ addDefaultAlt alts)
    : Alt.ctorAlt info k h ∈ alts := by
  grind [addDefaultAlt]

theorem addDefaultAlt_select
    {sig : Sigs} {Δ : Env} {J : JEnv} {ρ : ValEnv} {t : Impure.Trace} {Q : Impure.Post}
    {alts : Array (Alt .impure)} (hnd : CtorsNodup alts.toList)
    (heqv : ∀ a ∈ alts, ∀ b ∈ alts,
      Code.alphaEqv a.getCode b.getCode = true → Code.Wp sig Δ J ρ t Q a.getCode
        → Code.Wp sig Δ J ρ t Q b.getCode)
    {tag : Nat} {k : Code .impure}
    (hsel : selectAlt tag alts.toList = some k) (hk : Code.Wp sig Δ J ρ t Q k)
    : ∃ k', selectAlt tag (addDefaultAlt alts).toList = some k' ∧ Code.Wp sig Δ J ρ t Q k' := by
  rcases addDefaultAlt_cases alts with he | ⟨hsz, hnodef, he⟩ <;> rw [he]
  · exact ⟨k, hsel, hk⟩
  · have hm : (getMaxOccs alts).1 ∈ alts := getMaxOccs_mem (by omega)
    generalize (getMaxOccs alts).1 = m at hm
    simp only [Array.toList_push, Array.toList_filter]
    obtain ⟨a, ha, rfl, hs⟩ :=
      selectAlt_filter_append_default hnd
        (fun k hk => hnodef k (by simpa using hk))
        (fun a => ! Code.alphaEqv a.getCode m.getCode)
        m.getCode hsel
    refine ⟨_, hs, ?_⟩
    split
    · exact hk
    · next hp => exact heqv a (by simpa using ha) m hm (by simpa using hp) hk

theorem simplifyCases_refines
    {c : Cases .impure} (hwf : Code.CasesWF (.cases c)) (hh : Code.Hygienic (.cases c))
    {sig : Sigs} {Δ : Env} {J : JEnv} {ρ : ValEnv} {t : Impure.Trace} {Q : Impure.Post}
    : Code.Wp sig Δ J ρ t Q (.cases c) → Code.Wp sig Δ J ρ t Q (simplifyCases c) := by
  intro hw
  obtain ⟨hnd, -, hall⟩ := (Code.casesWF_cases c).1 hwf
  obtain ⟨dv, tag, k, hdv, hs, hsh, hsel, hk⟩ := Code.Wp.cases_of hnd hw
  have hsel₀ : selectAlt tag (filterUnreachable c.alts).toList = some k := by
    rw [filterUnreachable_toList]
    exact selectAlt_filter_unreach hsel (by rintro _ rfl; nomatch hk)
  have heqv
      : ∀ a ∈ filterUnreachable c.alts, ∀ b ∈ filterUnreachable c.alts,
        Code.alphaEqv a.getCode b.getCode = true → Code.Wp sig Δ J ρ t Q a.getCode
          → Code.Wp sig Δ J ρ t Q b.getCode := by
    intro a ha b hb hab
    have ha := mem_of_mem_filterUnreachable ha
    have hb := mem_of_mem_filterUnreachable hb
    refine Code.Wp.of_alphaEqv hab ((hh.alt ha).1) (hh.alt hb)
      (fun y hy hm => ?_)
      (hall a ha) (hall b hb)
    have hy' : Code.fv (.cases c) y ∨ Code.jfv (.cases c) y := by
      rcases hy with hy | hy
      · exact .inl ((Code.fv_cases _ _).2 (.inr ⟨b, hb, hy⟩))
      · exact .inr ((Code.jfv_cases _ _).2 ⟨b, hb, hy⟩)
    exact hh.2 y hy' ((Code.binders_sublist_of_mem ha).subset hm)
  obtain ⟨k', hsel', hk'⟩ :=
    addDefaultAlt_select (hnd.sublist (filterUnreachable_sublist _)) heqv hsel₀ hk
  have hsh' : CtorShapes dv tag
      (addDefaultAlt (filterUnreachable c.alts)).toList := fun info k'' h' hm hc =>
    hsh info k'' h'
      (by simpa using mem_of_mem_filterUnreachable (mem_addDefaultAlt_ctor (by simpa using hm))) hc
  unfold simplifyCases
  dsimp only
  split
  · simp_all [beq_iff_eq, Array.size_eq_zero_iff]
  · split
    · next h1 =>
        have hl : (addDefaultAlt (filterUnreachable c.alts)).toList.length = 1 := by simpa using h1
        obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 hl
        rw [ha] at hsel'
        have h0 : (addDefaultAlt (filterUnreachable c.alts))[0] = a := by
          rw [← Array.getElem_toList]; simp [ha]
        rw [h0, ← selectAlt_singleton hsel']
        exact hk'
    · grind [Cases.discr_updateAlts, Cases.typeName_updateAlts, Cases.alts_updateAlts,
        Code.Wp.cases_intro]

theorem Code.SC.refines
    {sig : Sigs} {Δ : Env} {Q : Impure.Post} {c c' : Code .impure} (h : Code.SC c c')
    : Code.CasesWF c → Code.Hygienic c
      → ∀ (J : JEnv) (ρ : ValEnv) (t : Impure.Trace),
        Code.Wp sig Δ J ρ t Q c → Code.Wp sig Δ J ρ t Q c' := by
  induction h using
    Code.SC.rec
      (motive_2 := fun as as' _ =>
        AltsRel
          (fun _ k k' =>
            Code.CasesWF k → Code.Hygienic k
              → ∀ (J : JEnv) (ρ : ValEnv) (t : Impure.Trace),
                Code.Wp sig Δ J ρ t Q k → Code.Wp sig Δ J ρ t Q k')
          as as') with
  | @cases tn rt d alts alts' hs ih =>
    intro hwf hh J ρ t hw
    have hf := Code.SC.alts_facts (tn := tn) (rt := rt) (d := d) exprEqvSpec hs
    obtain ⟨-, -, hall⟩ := (Code.casesWF_cases _).1 hwf
    refine simplifyCases_refines (Code.SC.alts_casesWF hs hwf) (hf.hygienic hh) ?_
    refine Code.Wp.cases_of_altsRel (c := ⟨tn, rt, d, ⟨alts⟩⟩) (c' := ⟨tn, rt, d, ⟨alts'⟩⟩) rfl rfl
      ih
      (fun a ha _ _ hr hk => ?_)
      hw
    have ha := Array.mem_def.2 ha
    exact hr (hall a ha) (hh.alt ha) J ρ t hk
  | jp _ _ ihb ihk =>
    intro hwf hh J ρ t hw
    exact Code.Wp.jp_of_refine
      (fun _ _ _ _ _ hb => ihb hwf.2.1 hh.jp_value _ _ _ hb)
      (fun _ hk => ihk hwf.2.2 hh.jp_cont _ _ _ hk)
      hw
  | let_ _ ih =>
    intro hwf hh J ρ t hw
    let .let K hK hty hk := hw
    exact .let K hK hty fun t' r hr => ih hwf.2 hh.let_cont J _ _ (hk t' r hr)
  | @letValues ps _ _ _ _ _ _ ih =>
    intro hwf hh J ρ t hw
    let .letValues K has hcall hk := hw
    have hhk : Code.Hygienic _ :=
      ⟨hh.1.sublist (List.sublist_append_right _ _), fun y hy hm => by
        by_cases hp : y ∈ ps.toList.map (·.fvarId)
        · exact (List.nodup_append.1 hh.1).2.2 y hp y hm rfl
        · exact hh.2 y (hy.imp (fun h => .inr ⟨hp, h⟩) id) (List.mem_append_right _ hm)⟩
    exact .letValues K has hcall fun t' rvs hr => ih hwf.2 hhk J _ _ (hk t' rvs hr)
  | oset _ ih | uset _ ih | sset _ ih | setTag _ ih | inc _ ih | dec _ ih | del _ ih =>
    intro hwf hh J ρ t hw
    have ih := ih hwf.2 (hh.cont rfl (fun x hx => by simp [Code.fv, hx]) fun x hx => hx)
    cases hw <;> constructor <;> first | assumption | exact ih _ _ _ ‹_›
  | ret | returnValues | jmp | unreach => exact fun _ _ _ _ _ hw => hw
  | nil => trivial
  | ctor _ _ ihk iha => exact ⟨⟨rfl, ihk⟩, iha⟩
  | default _ _ ihk iha => exact ⟨ihk, iha⟩

/-! ## Declarations and modules -/

theorem Decl.simpCase_refines
    {decl : Decl .impure} (hwf : Decl.WF decl)
    {sig : Sigs} {Δ : Env} {args : List Val} {t : Impure.Trace} {Q : Impure.Post}
    : Decl.wp sig Δ decl args t Q
      → Decl.wp sig Δ (SimpCaseSpec.Decl.simpCase decl) args t Q :=
  Decl.wp_of_mapCode rfl rfl rfl rfl
    (fun _ => id)
    fun c hv _ =>
      (Code.sc_simpCase c).refines (hwf.casesWF' hv) (hwf.hygienic hv) _ _ _

theorem impureModuleOk_simpCase
    {sig : Sigs} {Δ : Env} {decls : Array (Decl .impure)} (hwf : Decls.WF decls)
    (h : ModuleOk sig Δ decls)
    : ModuleOk sig Δ (decls.map SimpCaseSpec.Decl.simpCase) := by
  refine ⟨fun d' hd' args t Q hc' => ?_, fun d' hd' => ?_⟩
  all_goals obtain ⟨d, hd, rfl⟩ := Array.mem_map.1 hd'
  · exact Decl.simpCase_refines (hwf.decls d hd) (h.1 d hd args t Q hc')
  · exact h.2 d hd

end Lean.Compiler.LCNF.SimpCaseSpec
