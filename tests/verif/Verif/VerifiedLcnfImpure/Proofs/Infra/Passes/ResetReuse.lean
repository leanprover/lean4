module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.BoxingInput
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureRefines
public import Verif.VerifiedLcnfImpure.Passes.ResetReuse
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.ImpureOkPass
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.Sem
import all Lean.Compiler.LCNF.Basic

/-!
The `insertResetReuse` pass (`insertResetReuse_correct`): on input without reference counting
instructions, `reset` or `reuse` (`Decl.PreRC`), it keeps `ImpureOk` and what `PassFrame` records, and
its output refines its input at the Impure level.
-/

@[expose] public section

namespace Lean.Compiler.LCNF

open Sem

theorem insertResetReuse_correct
    {d d' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h : insertResetReuse.run d ctx s = .ok (d', s')) (hok : ImpureOk ⟨false, false⟩ d s)
    (hpre : ∀ x ∈ d, Decl.PreRC x)
    : ImpureOk ⟨false, false⟩ d' s' ∧ PassFrame d s d' s'
      ∧ ∀ sig, Impure.Refines sig (fun _ => True) d d' := by
  have hrel :=
    ResetReuseSpec.resetReuse_run_rel h hok.wf hpre (ResetReuseSpec.ImpureOk.resetReusePre hok)
  have hst := ResetReuseSpec.ImpureOk.resetReuse_frame hok hpre h
  refine ⟨
    ResetReuseSpec.ImpureOk.resetReuse rfl hok hpre h,
    .of_listRel
      (fun x x' hr => ⟨hr.name_eq, hr.params_size, DeclValue.code_back hr.value fun _ _ h => h⟩)
      hrel hst.1 hst.2.2.2.1 hst.2.1 hst.2.2.2.2,
    fun _ => ⟨fun _ _ => ResetReuseSpec.impureModuleOk_resetReuse hok.wf hpre hrel⟩
  ⟩

end Lean.Compiler.LCNF
