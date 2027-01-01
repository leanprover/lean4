module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ElimDead.Code
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Wp
import all Lean.Compiler.LCNF.Basic
import all Verif.VerifiedLcnfImpure.Passes.ElimDead
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ElimDead.Basic

/-!
The pure specification of `elimDeadVars` refines the Impure-level semantics, provided that calls
without arguments return.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ElimDeadSpec

open Sem
open Sem.Impure

theorem Code.ED.refines
    {sig : Sigs} {Δ : Env} (hΔ : Env.NullaryTotal sig Δ)
    (hnl : ∀ f ps, sig.params f = some ps → ps.isEmpty → sig.resultLayout f = none)
    {Q : Impure.Post} {c : Code .impure} {s : Used} {c' : Code .impure} {s' : Used}
    (h : Code.ED c s c' s')
    : ∀ J ρ t, Code.Wp sig Δ J ρ t Q c → Code.Wp sig Δ J ρ t Q c' := by
  induction h using
    Code.ED.rec
      (motive_2 := fun alts _ alts' _ _ =>
        ∀ J ρ t,
          AltsRel
            (fun _ k k' => Code.Wp sig Δ J ρ t Q k → Code.Wp sig Δ J ρ t Q k')
            alts alts') with
  | letKeep _ _ ih =>
    exact fun J ρ t (.let K hK hty hk) => .let K hK hty fun t' r hr => ih _ _ _ (hk t' r hr)
  | letDrop hk hu hs ih =>
    intro J ρ t (.let K hK _ hw)
    obtain ⟨v, hv⟩ := Impure.LetValue.wp_exists_of_safeToElim hΔ hnl hs hK
    refine (Code.Wp.congr_env _ fun y hy => ?_).1 (ih _ _ _ (hw t v hv))
    exact ValEnv.set_ne _ _ fun he => by simp [he ▸ hk.fv_used hy] at hu
  | jpKeep _ _ _ ihk ihb =>
    exact fun J ρ t => Code.Wp.jp_of_refine (fun _ _ _ _ _ => ihb _ _ _) (fun _ => ihk _ _ _)
  | jpDrop hk hu ih =>
    intro J ρ t (.jp _ _ hk')
    exact (Code.Wp.jset_of_not_jfv (fun hx => by simp [hk.jfv_used hx] at hu) _).1 (ih _ _ _ hk')
  | letValues _ ih =>
    exact fun J ρ t (.letValues K hvs hcall hk) =>
      .letValues K hvs hcall fun t' rvs hrvs => ih _ _ _ (hk t' rvs hrvs)
  | returnValues =>
    exact fun _ _ _ => id
  | cases _ ih =>
    exact fun J ρ t => Code.Wp.cases_of_altsRel rfl rfl (ih J ρ t) (fun _ _ _ _ hr h => hr h)
  | ctor _ _ ihk iha =>
    exact ⟨⟨rfl, ihk _ _ _⟩, iha _ _ _⟩
  | default _ _ ihk iha =>
    exact ⟨ihk _ _ _, iha _ _ _⟩
  | nil =>
    trivial
  | ret | jmp | unreach =>
    exact fun _ _ _ => id
  | osetKeep _ _ ih
  | usetKeep _ _ ih
  | ssetKeep _ _ ih
  | setTag _ ih
  | inc _ ih
  | dec _ ih
  | del _ ih =>
    intro J ρ t hw
    cases hw <;> constructor <;> first | assumption | exact ih _ _ _ ‹_›
  | osetDrop hk hu ih | usetDrop hk hu ih | ssetDrop hk hu ih =>
    intro J ρ t hw
    cases hw
    exact (Code.Wp.set_of_not_fv (fun hx => nomatch hu.symm.trans (hk.fv_used hx)) _).1
      (ih _ _ _ ‹_›)

/-! ## Declarations and modules -/

theorem Decl.elimDeadVars_refines
    {sig : Sigs} {Δ : Env} (hΔ : Env.NullaryTotal sig Δ)
    (hnl : ∀ f ps, sig.params f = some ps → ps.isEmpty → sig.resultLayout f = none)
    {decl : Decl .impure} {args : List Val} {t : Impure.Trace} {Q : Impure.Post}
    : Decl.wp sig Δ decl args t Q
      → Decl.wp sig Δ (ElimDeadSpec.Decl.elimDeadVars decl) args t Q :=
  Decl.wp_of_mapCode rfl rfl rfl rfl
    (fun _ => id)
    fun c _ _ => (Code.ed_elimDead c _).refines hΔ hnl _ _ _

theorem impureModuleOk_elimDeadVars
    {sig : Sigs} {Δ : Env} (hΔ : Env.NullaryTotal sig Δ)
    (hnl : ∀ f ps, sig.params f = some ps → ps.isEmpty → sig.resultLayout f = none)
    {decls : Array (Decl .impure)} (h : ModuleOk sig Δ decls)
    : ModuleOk sig Δ (decls.map ElimDeadSpec.Decl.elimDeadVars) := by
  refine ⟨fun d' hd' args t Q hc => ?_, fun d' hd' => ?_⟩
  all_goals obtain ⟨d, hd, rfl⟩ := Array.mem_map.1 hd'
  · exact Decl.elimDeadVars_refines hΔ hnl (h.1 d hd args t Q hc)
  · exact h.2 d hd

end Lean.Compiler.LCNF.ElimDeadSpec
