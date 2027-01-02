module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ElimDead.Basic
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.BoxingInput
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureRefines
public import Verif.VerifiedLcnfImpure.Passes.ElimDead
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ElimDead.LCtx
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ElimDead.Typed
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ElimDead.Syn
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ElimDead.Sem
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ElimDead.ImpureOkPass
import all Lean.Compiler.LCNF.Basic

/-!
The `elimDeadVars` pass (`elimDeadVars_correct`): it preserves `ImpureOk` and the state frame
`PassFrame`, and its output refines its input at the Impure level for contracts under which nullary
calls return (`Impure.Env.NullaryTotal`).

This module also exports the per-declaration theory of `Decl.elimDeadVars`, which `explicitBoxing`
applies to each of its output declarations: the pure specification (`ElimDead/Basic.lean`:
`ElimDeadSpec.Decl.elimDeadVars`, related to its input by `ElimDeadSpec.Code.ED`), the local
context frame (`Decl.elimDeadVars_lctx_binders`, `Decl.elimDeadVars_lctx`), and the invariants it
preserves (`Decl.elimDeadVars_wf`, `Decl.elimDeadVars_refines`, `Decl.elimDeadVars_impureTypedInv`,
`Decl.elimDeadVars_impureTypesKnown`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF

open Sem

theorem elimDeadVars_correct
    {d d' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h : (elimDeadVars (phase := .impure) (occurrence := 0)).run d ctx s = .ok (d', s'))
    (hok : ImpureOk ⟨false, false⟩ d s)
    : ImpureOk ⟨false, false⟩ d' s' ∧ PassFrame d s d' s'
      ∧ ∀ sig, (∀ f ps, sig.params f = some ps → ps.isEmpty → sig.resultLayout f = none)
        → Impure.Refines sig (Impure.Env.NullaryTotal sig) d d' := by
  refine ⟨
    (ElimDeadSpec.ImpureOk.elimDeadVars rfl hok h).1,
    (ElimDeadSpec.ImpureOk.elimDeadVars rfl hok h).2,
    fun _ hnl => ?_
  ⟩
  rw [elimDeadVars_run_eq h]
  exact ⟨fun _ hΔ => ElimDeadSpec.impureModuleOk_elimDeadVars hΔ hnl⟩

end Lean.Compiler.LCNF
