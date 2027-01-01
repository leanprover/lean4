module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Main
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Main
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Sem
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Wf
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Equiv
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Model
import all Verif.VerifiedLcnfImpure.Passes.ExplicitRC
import all Lean.Compiler.LCNF.Semantics.Generic.Invariants
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
import all Lean.Compiler.LCNF.Basic

/-!
`explicitRc` keeps `NGenFresh`: it keeps the name generator and the variables of the declarations.
-/

namespace Lean.Compiler.LCNF.ExplicitRcModel

open Sem

/-- `explicitRc` keeps `NGenFresh`. -/
public theorem explicitRc_ngenFresh
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (hrun : ExplicitRcSpec.Runs decls ctx s decls' s')
    (hpre : ∀ decl ∈ decls, Decl.RcPre s.sigs decl)
    (hjps : ∀ decl ∈ decls, Decl.JpsInLCtx s.lctx decl)
    (hin : ∀ decl ∈ decls, NGenFresh s.ngen decl)
    : ∀ decl ∈ decls', NGenFresh s'.ngen decl := by
  obtain ⟨hs, hrel⟩ := explicitRc_run_rcIns hrun hpre hjps
  intro d' hd'
  obtain ⟨d, hd, f, rfl, hf⟩ := hrel d' hd'
  have hi := hin d hd
  unfold NGenFresh at hi ⊢
  rw [hs.2]
  have hvars : Decl.vars { d with value := d.value.mapCode f } = Decl.vars d := by
    grind [Decl.vars, Decl.paramIds, DeclValue.mapCode, Code.RcIns.binders]
  rw [hvars]
  exact hi

end Lean.Compiler.LCNF.ExplicitRcModel
