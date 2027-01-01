module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureRefines
public import Verif.VerifiedLcnfImpure.Passes.Toposort
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.Toposort.Pass
import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Perm

/-!
The `toposort` pass (`toposort_correct`): on well-formed input it keeps the state, and its output is
a permutation of the input, so it is well-formed and has the semantics of the input at the Impure level
and at the Heap level. Every run on such input succeeds (`ToposortSpec.toposortPass_run`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF

open Sem

theorem toposort_correct
    {d d' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h : toposortPass.run d ctx s = .ok (d', s')) (hwf : Decls.WF d)
    : Decls.WF d' ∧ s' = s ∧ d'.toList.Perm d.toList ∧ (∀ sig, Impure.Refines sig (fun _ => True) d d')
      ∧ Heap.Refines d d' := by
  obtain ⟨hs, hp⟩ := ToposortSpec.toposortPass_run_eq h hwf.namesNodup
  exact ⟨
    hwf.perm hp,
    hs,
    hp,
    fun _ => ⟨fun _ _ => Impure.ModuleOk.perm hp⟩,
    ⟨fun _ _ => Heap.ModuleOk.perm hp⟩
  ⟩

end Lean.Compiler.LCNF
