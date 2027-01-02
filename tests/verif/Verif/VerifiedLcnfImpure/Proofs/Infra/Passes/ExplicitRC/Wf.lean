module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Sem
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Sem
import all Lean.Compiler.LCNF.Semantics.Generic.Invariants
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
import all Lean.Compiler.LCNF.Basic

/-!
Well-formedness of the output of `explicitRc`: inserting reference counting instructions keeps the
binders and `cases` of the input.
-/

namespace Lean.Compiler.LCNF.ExplicitRcModel

open Sem

theorem Code.RcIns.binders {c c' : Code .impure} (h : Code.RcIns c c')
    : Code.binders c' = Code.binders c := by
  induction h using Code.RcIns.rec (motive_2 := fun as as' _ => Alts.binders as' = Alts.binders as)
    <;> grind [Code.binders, Alts.binders]

theorem Code.RcIns.casesWF {c c' : Code .impure} (h : Code.RcIns c c')
    : Code.CasesWF c → Code.CasesWF c' :=
  h.allH (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => id)
    (fun _ _ _ _ _ _ _ => id)

end Lean.Compiler.LCNF.ExplicitRcModel
