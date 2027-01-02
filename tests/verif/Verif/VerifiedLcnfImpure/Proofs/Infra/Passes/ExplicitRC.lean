module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CompilerM
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Basic
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Basic
public import Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcTyped
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Main
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.NullaryOut
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.SynOut
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.CoverOut
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Reuse
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.NGenOut
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.LetsInLCtx
import all Lean.Compiler.LCNF.Basic

/-!
The `explicitRc` pass (`explicitRc_correct`): on input satisfying `RcInputOk`, its output satisfies
the precondition of `expandResetReuse` (`ExpandInputOk`), is well-formed and typed in the ownership
typing `RcTyped`, keeps the store (`StoreEq`), the signatures of the declarations and the calls
without arguments of declarations without parameters, and refines the input at the Impure level for
contracts under which the borrowing array accesses have the contracts of the originals.
-/

@[expose] public section

namespace Lean.Compiler.LCNF

open Sem

/-- The facts that `explicitRc` establishes about its output `d'` and state `s'`. -/
structure ExplicitRcOut
    (d : Array (Decl .impure)) (s : CompilerM.State) (d' : Array (Decl .impure))
    (s' : CompilerM.State)
    : Prop where
  expandInput : ExpandInputOk d' s'
  wf : Decls.WF d'
  store : StoreEq s s'
  typed : ∀ x ∈ d', Decl.RcTyped s.sigs x
  sigsKept : SigsKept d d'
  nullaryIn : Decls.NullaryIn (fun f => s.sigs.params f = some #[]) d'
  refines : Impure.Refines s.sigs BorrowedContractsAgree d d'

theorem explicitRc_correct
    {d d' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h : ExplicitRcSpec.Runs d ctx s d' s') (hin : RcInputOk d s)
    : ExplicitRcOut d s d' s' := by
  obtain ⟨w, hmap, hS, htyped, hout, h₁⟩ :=
    ExplicitRcModel.explicitRc_correct h hin.wf hin.rcPre hin.jps hin.borrowedSigs
      hin.borrowedResultLayouts hin.builtinSigs
  refine ⟨
    ⟨
      ExplicitRcModel.explicitRc_impureTypesKnown h hin.rcPre hin.jps hin.impureTypesKnown,
      ExplicitRcModel.explicitRc_reuseUnannotated h hin.wf hin.rcPre hin.jps,
      ExplicitRcModel.explicitRc_resetsSized h hin.rcPre hin.jps hin.resetsSized,
      ExplicitRcModel.explicitRc_reuseCoveredW h hin.wf hin.rcPre hin.jps hin.reuseCoveredW,
      ExplicitRcModel.explicitRc_setsUnprojected h hin.rcPre hin.jps hin.setsUnprojected,
      ExplicitRcModel.explicitRc_reusesObject h hin.rcPre hin.jps hin.reusesObject,
      ExplicitRcModel.explicitRc_ngenFresh h hin.rcPre hin.jps hin.ngen,
      ERSpec.explicitRc_letsInLCtx h hin.wf hin.rcPre hin.vars hin.lctx,
      fun x hx => (hout x hx).1,
      fun x hx => (hout x hx).2.1,
      fun x hx => (hout x hx).2.2
    ⟩,
    w,
    hS,
    htyped,
    .of_decl_of hmap (ExplicitRcModel.explicitRc_decl_of h hin.rcPre hin.jps),
    ExplicitRcModel.explicitRc_nullaryIn h hin.rcPre hin.jps (fun f fB hm hf => ?_) hin.nullary,
    ⟨h₁⟩
  ⟩
  obtain ⟨sig, sigB, h₁, h₂, -, hps⟩ := hin.borrowedSigs f fB hm
  simp only [Sigs.params, CompilerM.StateModel.sigs, h₁, h₂, Option.map_some, Option.some.injEq] at hf ⊢
  have hlen := congrArg List.length hps
  simp only [List.length_map, Array.length_toList, hf, List.length_nil] at hlen
  exact Array.eq_empty_of_size_eq_zero (by omega)

end Lean.Compiler.LCNF
