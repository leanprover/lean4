module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcPre
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureRefines
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Basic
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.CoverWeak
import all Lean.Compiler.LCNF.Basic
public import Verif.VerifiedLcnfImpure.Passes.ExplicitRC
import all Verif.VerifiedLcnfImpure.Passes.ExplicitRC

/-! The precondition of `explicitRc` (`RcInputOk`). -/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

/--
The input `decls` of `explicitRc` in the state `s`: the declarations are well-formed and satisfy the
precondition of the pass (`Decl.RcPre`), the local context records their join points, and the
signatures of the borrowing array accesses agree with the ones of the originals. The other facts are
the ones from which the output satisfies the precondition of `expandResetReuse` (`ExpandInputOk`)
and its calls without arguments call declarations without parameters.
-/
structure RcInputOk (decls : Array (Decl .impure)) (s : CompilerM.State) : Prop where
  wf : Decls.WF decls
  rcPre : ∀ d ∈ decls, Decl.RcPre s.sigs d
  jps : ∀ d ∈ decls, Decl.JpsInLCtx s.lctx d
  borrowedSigs : BorrowedSigsAgree s.impureSigs
  borrowedResultLayouts
    : ∀ f fB, (f, fB) ∈ borrowedVariants → s.sigs.resultLayout fB = s.sigs.resultLayout f
  builtinSigs : BuiltinSigsAgree s.impureSigs
  vars : ExplicitBoxingSpec.VarsDisjoint decls
  lctx : ∀ d ∈ decls, Decl.InLCtx s.lctx d
  ngen : ∀ d ∈ decls, NGenFresh s.ngen d
  impureTypesKnown : ∀ d ∈ decls, Decl.ImpureTypesKnown d
  resetsSized : ∀ d ∈ decls, Decl.ResetsSized d
  reuseCoveredW : ∀ d ∈ decls, Decl.ReuseCoveredW d
  setsUnprojected : ∀ d ∈ decls, Decl.SetsUnprojected d
  reusesObject : ∀ d ∈ decls, Decl.ReusesObject d
  nullary : Decls.NullaryIn (fun f => s.sigs.params f = some #[]) decls

end Lean.Compiler.LCNF.Sem

end

public section

namespace Lean.Compiler.LCNF.ExplicitRcSpec

/-- `explicitRc` run on `decls` in `ctx` and `s` returns `decls'` in `s'`. -/
def Runs
    (decls : Array (Decl .impure)) (ctx : CompilerM.Context) (s : CompilerM.State)
    (decls' : Array (Decl .impure)) (s' : CompilerM.State)
    : Prop :=
  explicitRc.run decls ctx s = .ok (decls', s')

end Lean.Compiler.LCNF.ExplicitRcSpec

end
