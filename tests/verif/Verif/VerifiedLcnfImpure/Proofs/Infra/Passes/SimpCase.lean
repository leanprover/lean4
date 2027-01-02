module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.BoxingInput
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureRefines
public import Verif.VerifiedLcnfImpure.Passes.SimpCase
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.SimpCase.ImpureOkPass
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.SimpCase.Sem
import all Lean.Compiler.LCNF.Basic

/-!
The `simpCase` pass (`simpCase_correct`): it keeps `ImpureOk`, moving it to the stage after `simpCase`,
and what `PassFrame` records, and its output refines its input at the Impure level.
-/

@[expose] public section

namespace Lean.Compiler.LCNF

open Sem

theorem simpCase_correct
    {d d' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h : simpCase.run d ctx s = .ok (d', s')) (hok : ImpureOk ⟨false, false⟩ d s)
    : ImpureOk ⟨true, false⟩ d' s' ∧ PassFrame d s d' s'
      ∧ ∀ sig, Impure.Refines sig (fun _ => True) d d' := by
  refine ⟨(SimpCaseSpec.ImpureOk.simpCase hok h).1, (SimpCaseSpec.ImpureOk.simpCase hok h).2, fun _ => ?_⟩
  rw [simpCase_run_eq h]
  exact ⟨fun _ _ => SimpCaseSpec.impureModuleOk_simpCase hok.wf⟩

end Lean.Compiler.LCNF
