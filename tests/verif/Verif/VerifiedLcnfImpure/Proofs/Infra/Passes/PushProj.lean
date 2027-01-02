module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.BoxingInput
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureRefines
public import Verif.VerifiedLcnfImpure.Passes.PushProj
public import Lean.Compiler.LCNF.Semantics.Heap.Contracts
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.PushProj.ImpureOkPass
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.PushProj.Sem
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.PushProj.Heap
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.PushProj.Store
import all Lean.Compiler.LCNF.Basic

/-!
The first occurrence of `pushProj`, on the output of `toImpure` (`pushProj_correct`): its output
satisfies the facts that the passes before `explicitBoxing` maintain (`ImpureOk`) and has no reference
counting instructions, `reset` or `reuse` (`Decl.PreRC`), the pass keeps what `PassFrame` records,
and the output refines the input at the Impure level.

Every later occurrence (`occurrence ≠ 0`) on well-formed input with known types
(`pushProj_correct_heap`), in particular the second one, which runs on code with reference counting
instructions: the output is well-formed, has the names of the input, the pass keeps the store, and
the output refines the input at the Heap level. When `occurrence ≠ 0`, the pass moves projections
only past other projections and into the alternatives of the `cases` after them, so a moved
projection reads the same heap as before.
-/

@[expose] public section

namespace Lean.Compiler.LCNF

open Sem

theorem pushProj_correct
    {d d' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h : (pushProj 0).run d ctx s = .ok (d', s')) (h₀ : ToImpureOk d s ctx)
    : ImpureOk ⟨false, false⟩ d' s' ∧ (∀ x ∈ d', Decl.PreRC x) ∧ PassFrame d s d' s'
      ∧ ∀ sig, Impure.Refines sig (fun _ => True) d d' := by
  have hrel := PushProjSpec.pushProj_run_rel h h₀.wf h₀.typesClosed
  have hpre := PushProjSpec.pushProj_preRC h h₀.wf h₀.typesClosed h₀.preRC
  have hsf : ∀ x ∈ d, Decl.SetsFollow x := fun x hx =>
    Decl.setsFollow_of_typed (h₀.typedInv x hx)
  have hp :=
    PushProjSpec.pushProj_run_lctx h h₀.wf h₀.typesClosed
      (fun d hd => (h₀.impureTypesKnown d hd).extraTypesClosed.2.1)
      h₀.letsFresh h₀.ngen
  refine ⟨
    PushProjSpec.ImpureOk.pushProj h₀ h,
    hpre,
    .of_listRel (fun x x' hr => ?_) hrel (by rw [hp.eq]) (by rw [hp.eq]) (by rw [hp.eq]) (by rw [hp.eq]),
    fun _ => ⟨fun _ _ =>
      PushProjSpec.impureModuleOk_pushProj h₀.wf h₀.typesClosed
        (fun x hx => (h₀.preRC x hx).1) hsf hrel⟩
  ⟩
  exact ⟨hr.name_eq, hr.params_size, hr.code_back⟩

/-- The first occurrence of `pushProj` on the output of `unboxResults`. -/
theorem pushProj_correct_of_impureOk
    {d d' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h : (pushProj 0).run d ctx s = .ok (d', s')) (h₀ : ImpureOk ⟨false, false⟩ d s)
    (hpre₀ : ∀ x ∈ d, Decl.PreRC x)
    : ImpureOk ⟨false, false⟩ d' s' ∧ (∀ x ∈ d', Decl.PreRC x) ∧ PassFrame d s d' s'
      ∧ ∀ sig, Impure.Refines sig (fun _ => True) d d' := by
  have hrel := PushProjSpec.pushProj_run_rel h h₀.wf h₀.typesClosed
  have hpre := PushProjSpec.pushProj_preRC h h₀.wf h₀.typesClosed hpre₀
  have hp :=
    PushProjSpec.pushProj_run_lctx h h₀.wf h₀.typesClosed
      (fun d hd => (h₀.impureTypesKnown d hd).extraTypesClosed.2.1)
      h₀.letsFresh h₀.ngen
  refine ⟨
    PushProjSpec.ImpureOk.pushProj_of_impureOk h₀ hpre₀ h,
    hpre,
    .of_listRel (fun x x' hr => ?_) hrel (by rw [hp.eq]) (by rw [hp.eq]) (by rw [hp.eq]) (by rw [hp.eq]),
    fun _ => ⟨fun _ _ =>
      PushProjSpec.impureModuleOk_pushProj h₀.wf h₀.typesClosed
        (fun x hx => (hpre₀ x hx).1) h₀.setsFollow hrel⟩
  ⟩
  exact ⟨hr.name_eq, hr.params_size, hr.code_back⟩

theorem pushProj_correct_heap
    {occurrence : Nat} (hocc : occurrence ≠ 0) {d d' : Array (Decl .impure)}
    {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h : (pushProj occurrence).run d ctx s = .ok (d', s'))
    (hwf : Decls.WF d) (htk : ∀ x ∈ d, Decl.ImpureTypesKnown x)
    : Decls.WF d' ∧ StoreEq s s' ∧ d'.toList.map (·.name) = d.toList.map (·.name)
      ∧ Heap.Refines d d' := by
  have htc x hx := (htk x hx).typesClosed
  have hrel := PushProjSpec.pushProj_run_rel h hwf htc
  exact ⟨
    PushProjSpec.decls_pushProj_wf hwf htc hrel,
    pushProj_storeEq h,
    AlphaEqv.ListRel.map_eq (fun _ _ hr => hr.name_eq) hrel,
    pushProj_refines_heap hocc h hwf htc
  ⟩

end Lean.Compiler.LCNF
