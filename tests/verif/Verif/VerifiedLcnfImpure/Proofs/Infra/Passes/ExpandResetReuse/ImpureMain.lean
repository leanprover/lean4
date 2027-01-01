module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.ImpureSimReset
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.TypedMain
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.ImpureSimReset
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.ImpureSimReuse
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.ImpureSim
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.ImpureInv
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Basic
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.TypedMain
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Typed
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Basic
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Fact
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Decl
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Spec
import all Lean.Compiler.LCNF.Semantics.Generic.Invariants
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.CoverWeak
import all Lean.Compiler.LCNF.Semantics.Generic.Sigs
import all Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcTyped
import all Lean.Compiler.LCNF.Semantics.Impure.Wp
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Impure.Wp
import all Lean.Compiler.LCNF.Semantics.Impure.Base
import all Lean.Compiler.LCNF.Basic
import Verif.VerifiedLcnfImpure.Proofs.Infra.AdequacyTok.SimJump

/-!
The Impure-level refinement of `expandResetReuse`: the output of the one-pass relation `Code.ERT`
refines its input (`Code.ERT.sim`), and so the output of the pass refines its input declaration by
declaration (`Impure.Decl.wp_of_out`) and as a module (`expandResetReuse_refines`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ERSpec

open ImpureType Sem
open Sem.Impure

section
variable {sig : Sigs} {Δ : Env} {L : LetVals} {R OP : List FVarId}

mutual

/-- The output of `Code.ERT` refines its input under `ImpureInv`. -/
theorem Code.ERT.sim
    : ∀ {T : TMap} {rt : Expr} {c₀ c' : Code .impure},
      Code.ERT L T rt c₀ c' → SimGoal sig Δ L R OP T c₀ c'
  | _, _, _, _, .decT _ _ hk => sim_decT (Code.ERT.sim hk)
  | _, _, _, _, .dec _ hk => sim_dec (Code.ERT.sim hk)
  | _, _, _, _, .reuseT hv hT hcol hb =>
    sim_reuse hv hT hcol (Code.ERT.binders_sub hb) (Code.ERT.sim hb)
  | _, _, _, _, .let_ hnr hre hk =>
    sim_let hnr hre (Code.ERT.sim hk)
  | _, _, _, _, .letValues hk =>
    sim_letValues (Code.ERT.binders_sub hk) (Code.ERT.sim hk)
  | _, _, _, _, .reset hs hmask hv hk =>
    sim_reset hs hmask hv (Code.ERT.binders_sub hk) (Code.ERT.sim hk)
  | _, _, _, _, .jp hb hk =>
    sim_jp (Code.ERT.binders_sub hb) (Code.ERT.binders_sub hk) (Code.ERT.sim hb) (Code.ERT.sim hk)
  | _, _, _, _, .cases ha => sim_cases (Alts.ERT.sim ha)
  | _, _, _, _, .oset _ => sim_oset
  | _, _, _, _, .uset hk => sim_uset (Code.ERT.sim hk)
  | _, _, _, _, .sset hk => sim_sset (Code.ERT.sim hk)
  | _, _, _, _, .setTag _ => sim_setTag
  | _, _, _, _, .inc hk => sim_inc (Code.ERT.sim hk)
  | _, _, _, _, .del hk => sim_del (Code.ERT.sim hk)
  | _, _, _, _, .jmp => sim_jmp
  | _, _, _, _, .ret => sim_ret
  | _, _, _, _, .retValues => sim_returnValues
  | _, _, _, _, .unreach => sim_unreach

theorem Alts.ERT.sim
    : ∀ {T : TMap} {rt : Expr} {as as' : List (Alt .impure)},
      Alts.ERT L T rt as as' → ImpureAltsGoal sig Δ L R OP T as as'
  | _, _, _, _, .nil => sim_alts_nil
  | _, _, _, _, .ctorAlt hk ha =>
    sim_alts_ctor (Code.ERT.binders_sub hk) (Alts.ERT.binders_sub ha) (Code.ERT.sim hk)
      (Alts.ERT.sim ha)
  | _, _, _, _, .default hk ha =>
    sim_alts_default (Code.ERT.binders_sub hk) (Alts.ERT.binders_sub ha) (Code.ERT.sim hk)
      (Alts.ERT.sim ha)

end

end

theorem bindAll_some_mem {ρ : ValEnv} {x : FVarId}
    : ∀ {ps : List (Param .impure)} {vs : List Val},
      (ρ.bindAll ps vs x).isSome → (ρ x).isSome ∨ x ∈ ps.map (·.fvarId) := by
  intro ps vs h
  by_cases hx : x ∈ ps.map (·.fvarId)
  · exact .inr hx
  · rw [ValEnv.bindAll_apply_of_not_mem hx] at h; exact .inl h

/--
The output of `expandResetReuse` for a declaration with the token discipline `Decl.TokOk`, unique
binders, the `let`s of the local context, covered reuses and no sets of projected or reset variables
refines the declaration.
-/
theorem Impure.Decl.wp_of_out
    {lctx : LCtx} {decl decl' : Decl .impure} (hout : DeclOut (lvOf lctx) decl decl')
    (htok : Decl.TokOk decl) (hu : Decl.UniqueBinders decl) (hl : Decl.LetsInLCtx lctx decl)
    (hcov : Decl.ReuseCoveredW decl) (hsu : Decl.SetsUnprojected decl)
    (sig : Sigs) (Δ : Env) (args : List Val) (tr : Impure.Trace) (Q : Impure.Post)
    : Decl.wp sig Δ decl args tr Q → Decl.wp sig Δ decl' args tr Q := by
  obtain ⟨v, rfl, hv⟩ := hout
  refine Decl.wp_of_body rfl rfl rfl
    (fun c hc => ?_)
    (fun e hc => by rw [hc] at hv; exact hv)
    fun _ => id
  rw [hc] at hv
  obtain ⟨c', rfl, hc', hnd'⟩ := hv
  refine ⟨c', rfl, fun K hw => ?_⟩
  rcases hc' with rfl | hc'
  · exact hw
  have hu' : (Decl.paramIds decl ++ Code.binders c).Nodup := by
    have hu₀ := hu; unfold Decl.UniqueBinders at hu₀; rw [hc] at hu₀; exact hu₀
  have hl' : (∀ p ∈ decl.params.toList, lvOf lctx p.fvarId = none) ∧ Code.LetsIn (lvOf lctx) c := by
    unfold Decl.LetsInLCtx at hl; rw [hc] at hl; exact hl
  have hcov' : Code.ReuseCoveredW c := by
    unfold Decl.ReuseCoveredW at hcov; rw [hc] at hcov; exact hcov
  have hsu' : Code.SetsUnprojected [] c := by
    unfold Decl.SetsUnprojected at hsu; rw [hc] at hsu; exact hsu
  have hnd := (List.nodup_append.1 hu').2.1
  have hnd₁ := hnd' hu
  have hbc : ∀ x ∈ Code.binders c, x ∉ Decl.paramIds decl := fun x hx hp =>
    (List.nodup_append.1 hu').2.2 x hp x hx rfl
  have hbc' : ∀ x ∈ Code.binders c', x ∉ Decl.paramIds decl := fun x hx hp =>
    (List.nodup_append.1 hnd₁).2.2 x hp x hx rfl
  have htok : Code.TokOk (Code.resetVars c) (Code.oprojVars c) [] c := by
    unfold Decl.TokOk at htok; rw [hc] at htok; exact htok
  have hρ
      : ∀ x, ((ValEnv.empty.bindAll decl.params.toList args) x).isSome → x ∈ Decl.paramIds decl :=
    fun x hx => (bindAll_some_mem hx).resolve_left (by simp [ValEnv.empty])
  have hLp : ∀ x, x ∈ Decl.paramIds decl → lvOf lctx x = none := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx; exact hl'.1 p hp
  refine Code.ERT.sim (R := Code.resetVars c) (OP := Code.oprojVars c) hc' [] [] JEnv.empty
    JEnv.empty _ _ _ _ ?_ hw
  exact {
    tok := htok
    kdom := fun _ h => by cases h
    sets := hsu'
    pscope := fun y v q h1 h2 => by rw [hLp y (hρ y (by rw [h1]; rfl))] at h2; cases h2
    lets := hl'.2
    cov := hcov'
    ndi := hnd
    nd := (List.nodup_append.1 hnd₁).2.1
    bsub := Code.ERT.binders_sub hc'
    rsub := fun _ h => h
    osub := fun _ h => h
    bfresh := fun x hx => by rw [ValEnv.bindAll_apply_of_not_mem (hbc x hx)]; rfl
    ofresh := fun x hx hx' => hbc' x hx' (hρ x hx)
    jfresh := fun _ _ _ h => h.elim
    r1 := fun _ v _ h => ⟨v, h, .refl _ _⟩
    rJ := fun _ _ _ _ h => h.elim
    tflag := fun _ _ _ h => by cases h
    tctor := fun _ _ _ h => by cases h
    treset := fun _ _ _ h => by cases h
    tlet := fun _ _ _ h => by cases h
    tdom := fun _ _ _ h => by cases h
    piO := fun y v i q h h1 h2 => by rw [hLp y (hρ y (by rw [h1]; rfl))] at h2; cases h2
    piU := fun y v i q h h1 h2 => by rw [hLp y (hρ y (by rw [h1]; rfl))] at h2; cases h2
    piS := fun y v n off q h h1 h2 => by rw [hLp y (hρ y (by rw [h1]; rfl))] at h2; cases h2
    opi := fun y i q h h1 h2 => by rw [hLp y (hρ y h1)] at h2; cases h2
  }

/--
A successful run of `expandResetReuse` on declarations with covered reuses, no sets of projected or
reset variables, positive `inc`s, `dec`s of tokens with count one and the token discipline refines
the module in the Impure-level semantics, for every signature, arity and contract environment.
-/
theorem expandResetReuse_refines
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h : expandResetReuse.run decls ctx s = .ok (decls', s')) (hwf : Decls.WF decls)
    (hlets : ∀ decl ∈ decls, Decl.LetsInLCtx s.lctx decl)
    (hng : ∀ decl ∈ decls, NGenFresh s.ngen decl) (hcov : ∀ decl ∈ decls, Decl.ReuseCoveredW decl)
    (hsu : ∀ decl ∈ decls, Decl.SetsUnprojected decl) (hinc : ∀ decl ∈ decls, Decl.IncsPos decl)
    (hdec : ∀ decl ∈ decls, Decl.ResetDecsOne decl) (htok : ∀ decl ∈ decls, Decl.TokOk decl)
    : ∀ sig Δ, ModuleOk sig Δ decls → ModuleOk sig Δ decls' := by
  have hrel := (expandResetReuse_run_rel h hwf hlets hng hinc hdec).1
  have hmem
      : ∀ decl' ∈ decls', ∃ decl ∈ decls, DeclOut (lvOf s.lctx) decl decl' := fun decl' hd' => by
    obtain ⟨decl, hd, hout⟩ := listRel_mem hrel decl' (Array.mem_toList_iff.2 hd')
    exact ⟨decl, Array.mem_toList_iff.1 hd, hout⟩
  have hname
      : ∀ {decl decl' : Decl .impure},
        DeclOut (lvOf s.lctx) decl decl' → decl'.name = decl.name := by
    rintro decl decl' ⟨v, rfl, -⟩; rfl
  refine fun sig Δ hm => ⟨fun decl' hd' args tr Q hΔ => ?_, fun decl' hd' => ?_⟩
  · obtain ⟨decl, hd, hout⟩ := hmem decl' hd'
    rw [hname hout] at hΔ
    exact Impure.Decl.wp_of_out hout (htok decl hd) (hwf.decls decl hd).uniqueBinders
      (hlets decl hd) (hcov decl hd) (hsu decl hd) sig Δ args tr Q (hm.1 decl hd args tr Q hΔ)
  · obtain ⟨decl, hd, v, rfl, -⟩ := hmem decl' hd'
    exact hm.2 decl hd

end Lean.Compiler.LCNF.ERSpec
