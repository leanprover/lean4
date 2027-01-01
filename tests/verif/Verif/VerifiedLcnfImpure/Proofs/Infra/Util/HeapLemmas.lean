module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Heap.Lemmas
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Renames
import all Lean.Compiler.LCNF.Basic

/-!
Heap-level module correctness (`Heap.ModuleOk`) of declarations that refine related declarations.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open Heap

/-! ## Modules -/

section Modules

open AlphaEqv

variable {R : Decl .impure → Decl .impure → Prop} {decls decls' : Array (Decl .impure)}

/--
If every declaration of `decls'` is related to a declaration of `decls` with the same name and
signature that it refines at the Heap level, Heap-level module correctness carries over.
-/
theorem Heap.ModuleOk.of_listRel
    {S : Sigs} {Δ : Env}
    (hrel : ListRel R decls.toList decls'.toList)
    (hR : ∀ d ∈ decls, ∀ d',
      R d d'
        → d'.name = d.name ∧ ∀ args t σ Q, Decl.wp S Δ d args t σ Q → Decl.wp S Δ d' args t σ Q)
    (hsig : ∀ d ∈ decls, ∀ d', R d d' → ∀ s, Heap.Decl.SigAgrees s d → Heap.Decl.SigAgrees s d')
    (h : ModuleOk S Δ decls)
    : ModuleOk S Δ decls' := by
  have ⟨h1, h2⟩ :=
    Decls.moduleOk_of_listRel (Ctx := List Val × Impure.Trace × Heap.State × Heap.Post) (S := S)
      (Ag := fun s d => Heap.Decl.SigAgrees s.signature d)
      (Δ := fun n c => Δ n c.1 c.2.1 c.2.2.1 c.2.2.2)
      (Wp := fun d c => Decl.wp S Δ d c.1 c.2.1 c.2.2.1 c.2.2.2) hrel
      (fun d hd d' hr => let ⟨hn, hw⟩ := hR d hd d' hr; ⟨hn, fun c => hw c.1 c.2.1 c.2.2.1 c.2.2.2⟩)
      (fun d hd d' hr s => hsig d hd d' hr s.signature)
      (fun d hd c => h.1 d hd c.1 c.2.1 c.2.2.1 c.2.2.2) h.2
  exact ⟨fun d' hd' args t σ Q => h1 d' hd' (args, t, σ, Q), h2⟩

end Modules

end Lean.Compiler.LCNF.Sem
