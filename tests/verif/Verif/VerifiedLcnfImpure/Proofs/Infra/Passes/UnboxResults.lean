module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.BoxingInput
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureRefines
public import Verif.VerifiedLcnfImpure.Passes.UnboxResults
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.UnboxResults.ImpureOkPass
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.UnboxResults.Sem
import all Lean.Compiler.LCNF.Basic

/-!
The `unboxResults` pass (`unboxResults_correct`): on the output of `toImpure` (`ToImpureOk`), it
establishes `ImpureOk ⟨false, false⟩`, preserves `Decl.PreRC` and `PassFrame`, and refines its
input at the Impure level.
-/

@[expose] public section

namespace Lean.Compiler.LCNF

open Sem

theorem unboxResults_correct
    {d d' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h : unboxResults.run d ctx s = .ok (d', s')) (h₀ : ToImpureOk d s ctx)
    : ImpureOk ⟨false, false⟩ d' s' ∧ (∀ x ∈ d', Decl.PreRC x) ∧ PassFrame d s d' s'
      ∧ Impure.Refines s.sigs (fun _ => True) d d' := by
  obtain ⟨hok, hpre, hfr⟩ := UnboxResultsSpec.ImpureOk.unboxResults h₀ h
  obtain ⟨ho, _⟩ := UnboxResultsSpec.toImpureOk_run_out h₀ h
  have hsf : ∀ x ∈ d, Decl.SetsFollow x := fun x hx =>
    Decl.setsFollow_of_typed (h₀.typedInv x hx)
  refine ⟨hok, hpre, hfr, ⟨fun _ _ => UnboxResultsSpec.impureModuleOk_unboxResults
    (fun d hd c hc f hf => by
      have hkn := h₀.sigsKnown d hd c hc f hf
      simp only [CompilerM.StateModel.sigs, Sigs.resultLayout]
      cases hs : s.impureSigs[f]? <;> simp [hs] at hkn ⊢)
    (fun f rl hrf => (h₀.resultLayoutsOk f rl hrf).1)
    h₀.wf h₀.ngen hsf h₀.resultLayoutsCtorOk ho.rel⟩⟩

end Lean.Compiler.LCNF
