module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.PushProj.Code
import all Lean.Compiler.LCNF.Basic

/-!
The outputs of `pushProj` satisfy the well-formedness invariants of
`Semantics/Generic/Invariants.lean`: the pure result is closed and keeps the other invariants except
unique binders, and the renaming transports them and makes the binders unique.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.PushProjSpec

open Sem InternalizeSpec

theorem decls_pushProj_wf
    {sinkPaps : Bool} {decls decls' : Array (Decl .impure)}
    (hwf : Decls.WF decls) (htc : ∀ decl ∈ decls, Decl.TypesClosed decl)
    (hrel : AlphaEqv.ListRel (Rel sinkPaps) decls.toList decls'.toList)
    : Decls.WF decls' :=
  hwf.of_listRel hrel
    (fun _ _ hr => hr.name_eq)
    fun d hd _ hr =>
      have ⟨hc, hs, hw, _⟩ := Decl.pushProj_invariants (sinkPaps := sinkPaps) (hwf.decls d hd) (htc d hd)
      hr.wf hc hs hw

end Lean.Compiler.LCNF.PushProjSpec
