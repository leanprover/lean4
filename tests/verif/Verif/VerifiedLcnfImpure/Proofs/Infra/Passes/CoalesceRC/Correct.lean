module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.CoalesceRC.Sim
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.CoalesceRC.Facts
public import Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcTypedTok
import all Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcTypedTok
import all Lean.Compiler.LCNF.Semantics.Impure.Wp
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Impure.Wp
import all Lean.Compiler.LCNF.Semantics.Generic.Invariants
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.ImpureTyped
import all Lean.Compiler.LCNF.Basic

/-!
The facts about `Decl.coal` behind the correctness of `coalesceRC`: it keeps well-formedness, known
types, `RcTypedTok` and the Impure-level semantics of a declaration.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.CoalSpec

open ImpureType Sem
open Sem.Impure

theorem Decl.coal_value (decl : Decl .impure)
    : (Decl.coal decl).value = decl.value.mapCode (Code.coal (fun _ => 0) (fun _ => 0)) :=
  rfl

theorem Decl.coal_code
    {decl : Decl .impure} {c' : Code .impure} (h : (Decl.coal decl).value = .code c')
    : ∃ c, decl.value = .code c ∧ CoalRel c c' := by
  rw [Decl.coal_value] at h
  cases hv : decl.value with
  | code c => rw [hv] at h; cases h; exact ⟨c, rfl, CoalSpec.coal_rel _ _ c⟩
  | extern e => rw [hv] at h; cases h

theorem Decl.coal_rcTypedTok
    {S : Sigs} {decl : Decl .impure} (hwf : Decl.WF decl) (h : Decl.RcTypedTok S decl)
    : Decl.RcTypedTok S (Decl.coal decl) := by
  unfold Decl.RcTypedTok at h ⊢
  rw [Decl.coal_value]
  cases hv : decl.value with
  | code c =>
    rw [hv] at h
    have :=
      coal_sim h
        (I := fun _ => 0)
        (D := fun _ => 0)
        (SimInv.fresh (fun _ _ => rfl) (hwf.hygienic hv)) (outCtx_addE _ _)
    simpa [DeclValue.mapCode, addE_zero, Decl.coal] using this
  | extern e => simp [DeclValue.mapCode]

theorem Decl.coal_wf {decl : Decl .impure} (hwf : Decl.WF decl) : Decl.WF (Decl.coal decl) := by
  have hu := hwf.uniqueBinders
  have hcl := hwf.closed
  unfold Decl.UniqueBinders at hu
  unfold Decl.Closed at hcl
  have hcw : Decl.CasesWF (Decl.coal decl) :=
    Decl.All.of_value
      (fun c' hc' => by
        obtain ⟨c, hv, hr⟩ := Decl.coal_code hc'
        exact ⟨c, hv, hr.casesWF⟩)
      hwf.casesWF
  refine ⟨?_, ?_, hcw⟩ <;> first | unfold Decl.UniqueBinders | unfold Decl.Closed
  all_goals
    rw [Decl.coal_value]
    cases hv : decl.value with
    | extern e =>
      simp only [hv] at hu
      first
      | (simp [DeclValue.mapCode, Decl.coal]; done)
      | simpa [DeclValue.mapCode, Decl.paramIds, Decl.coal] using hu
    | code c =>
      simp only [hv] at hu hcl
      have hr := CoalSpec.coal_rel (fun _ => 0) (fun _ => 0) c
      simp only [DeclValue.mapCode]
      first
      | (simpa [Decl.paramIds, hr.binders, Decl.coal] using hu)
      | exact ⟨fun x hx => hcl.1 x (hr.fv x hx), fun x hx => hcl.2 x (hr.jfv x hx)⟩

theorem Decl.coal_impureTypesKnown {decl : Decl .impure} (h : Decl.ImpureTypesKnown decl)
    : Decl.ImpureTypesKnown (Decl.coal decl) := ⟨
  h.1,
  h.2.1,
  Decl.All.of_value
    (fun c' hc' => by
      obtain ⟨c, hv, hr⟩ := Decl.coal_code hc'
      exact ⟨c, hv, hr.impureTypesKnown⟩)
    h.2.2
⟩

theorem Decl.coal_indicesInBounds {decl : Decl .impure} (h : Decl.IndicesInBounds decl)
    : Decl.IndicesInBounds (Decl.coal decl) :=
  Decl.All.of_value
    (fun c' hc' => by
      obtain ⟨c, hv, hr⟩ := Decl.coal_code hc'
      exact ⟨c, hv, hr.indicesInBounds⟩)
    h

theorem Decl.coal_decsDead {decl : Decl .impure} (h : Decl.DecsDead decl)
    : Decl.DecsDead (Decl.coal decl) := by
  unfold Decl.DecsDead at h ⊢
  rw [Decl.coal_value]
  cases hv : decl.value with
  | extern e => simp [DeclValue.mapCode]
  | code c =>
    rw [hv] at h
    simp only [DeclValue.mapCode]
    exact (CoalSpec.coal_rel (fun _ => 0) (fun _ => 0) c).decsDead h

theorem coal_wf {decls : Array (Decl .impure)} (hwf : Decls.WF decls)
    : Decls.WF (decls.map Decl.coal) := by
  refine ⟨?_, fun decl' hd' => ?_⟩
  · have : (decls.map Decl.coal).toList.map (·.name) = decls.toList.map (·.name) := by
      simp [Function.comp_def, Decl.coal]
    rw [this]
    exact hwf.namesNodup
  · obtain ⟨decl, hd, rfl⟩ := Array.mem_map.1 hd'
    exact Decl.coal_wf (hwf.decls decl hd)

theorem Decl.coal_impureWp
    {sig : Sigs} {Δ : Env} {decl : Decl .impure} {args : List Val} {t : Impure.Trace}
    {Q : Impure.Post} (h : Decl.wp sig Δ decl args t Q)
    : Decl.wp sig Δ (Decl.coal decl) args t Q :=
  Decl.wp_of_mapCode (decl₁ := decl) rfl rfl rfl rfl
    (fun _ => id)
    (fun c _ _ => (CoalSpec.coal_rel (fun _ => 0) (fun _ => 0) c).impureWp _ _ _ _)
    rfl
    h

theorem coal_mem
    {decls : Array (Decl .impure)} {decl' : Decl .impure} (h : decl' ∈ decls.map Decl.coal)
    : ∃ decl ∈ decls, decl' = Decl.coal decl := by
  grind

end Lean.Compiler.LCNF.CoalSpec
