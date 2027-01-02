module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.BoxingInput
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureRefines
public import Verif.VerifiedLcnfImpure.Passes.InferBorrow
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.InferBorrow.ApplyLCtxPass
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.InferBorrow.Sem
import all Lean.Compiler.LCNF.Basic

/-!
The `inferBorrow` pass (`inferBorrow_correct`): on input satisfying `ImpureOk` after `simpCase`, its
output satisfies the input facts of `explicitBoxing` (`BoxingInputOk`), the pass keeps what
`PassFrame` records (it saves the output in the store, with the result and parameter types of the
input), and its output refines its input at the Impure level.
-/

@[expose] public section

namespace Lean.Compiler.LCNF

open Sem

theorem inferBorrow_correct
    {d d' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h : inferBorrow.run d ctx s = .ok (d', s')) (hok : ImpureOk ⟨true, false⟩ d s)
    (hphase : ctx.phase = .impure)
    : BoxingInputOk d' s' ∧ PassFrame d s d' s' ∧ ∀ sig, Impure.Refines sig (fun _ => True) d d' := by
  have hrc : ∀ x ∈ d, Decl.NoRC x := fun x hx =>
    InferBorrowSpec.Decl.noRC_of_preBoxing (hok.preBoxing x hx)
  obtain ⟨hrel, henv, -, hsv⟩ := InferBorrowSpec.inferBorrow_run_rel h hok.wf hrc
  refine ⟨
    InferBorrowSpec.ImpureOk.inferBorrow_boxingInput hok h hphase,
    ⟨
      henv,
      InferBorrowSpec.inferBorrow_run_cache h hok.wf hrc,
      InferBorrowSpec.inferBorrow_run_resultLayouts h hok.wf hrc,
      fun f => ?_,
      fun f hf => hsv.sigsFrame f hf,
      AlphaEqv.ListRel.map_eq (f := (·.name)) (g := (·.name)) (fun _ _ hr => hr.name_eq) hrel,
      fun x' hx' ⟨hsz, hc⟩ => ?_
    ⟩,
    fun _ => ⟨
      fun _ _ => InferBorrowSpec.impureModuleOk_inferBorrow hrel
    ⟩
  ⟩
  · by_cases hf : ∃ x' ∈ d', x'.name = f
    · obtain ⟨x', hx', rfl⟩ := hf
      obtain ⟨x, hx, hr⟩ := hrel.exists_of_mem_array hx'
      obtain ⟨sig, hs, hag⟩ := hok.saved x hx
      rw [hsv.sig x' hx', hr.name_eq, hs, Option.map_some, Option.map_some]
      simp only [sigTypes, paramTypes, hag.1, hr.type_eq]
      exact congrArg
        (fun l => some (x.type, l))
        (hag.2.trans (InferBorrowSpec.Params.BorrowEq.types_eq hr.params)).symm
    · rw [hsv.sigsFrame f fun x hx he => hf ⟨x, hx, he⟩]
  · obtain ⟨x, hx, hr⟩ := hrel.exists_of_mem_array hx'
    exact ⟨
      x,
      hx,
      hr.name_eq.symm,
      hr.params_size ▸ hsz,
      DeclValue.code_back hr.value (fun _ _ h => h) hc
    ⟩

end Lean.Compiler.LCNF
