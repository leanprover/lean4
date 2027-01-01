module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Heap.Wp
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Impure.Wp

/-!
Well-formedness and module correctness (at the Impure level and at the Heap level) of a list of
declarations are invariant under permutations.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

variable {decls decls' : Array (Decl .impure)}

theorem mem_of_perm (h : decls'.toList.Perm decls.toList) {d : Decl .impure} (hd : d ∈ decls')
    : d ∈ decls :=
  Array.mem_toList_iff.1 (h.mem_iff.1 (Array.mem_toList_iff.2 hd))

theorem Decls.WF.perm (h : decls'.toList.Perm decls.toList) (hwf : Decls.WF decls)
    : Decls.WF decls' :=
  ⟨(h.map _).nodup_iff.2 hwf.namesNodup, fun d hd => hwf.decls d (mem_of_perm h hd)⟩

theorem Impure.ModuleOk.perm
    {sig : Sigs} {Δ : Impure.Env}
    (h : decls'.toList.Perm decls.toList) (hok : Impure.ModuleOk sig Δ decls)
    : Impure.ModuleOk sig Δ decls' :=
  ⟨fun d hd => hok.1 d (mem_of_perm h hd), fun d hd => hok.2 d (mem_of_perm h hd)⟩

theorem Heap.ModuleOk.perm
    {S : Sigs} {Δ : Heap.Env} (h : decls'.toList.Perm decls.toList) (hok : Heap.ModuleOk S Δ decls)
    : Heap.ModuleOk S Δ decls' :=
  ⟨fun d hd => hok.1 d (mem_of_perm h hd), fun d hd => hok.2 d (mem_of_perm h hd)⟩

end Lean.Compiler.LCNF.Sem
