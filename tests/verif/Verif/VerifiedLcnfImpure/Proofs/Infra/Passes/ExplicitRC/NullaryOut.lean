module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Main
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.Defs
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Main
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Sem
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Equiv
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Model
import all Verif.VerifiedLcnfImpure.Passes.ExplicitRC
import all Lean.Compiler.LCNF.Semantics.Heap.Contracts
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.Defs
import all Lean.Compiler.LCNF.Basic

/-!
Calls without arguments in the output of `explicitRc`: the pass only inserts `inc` and `dec` and
renames array accesses to their borrowing variants (`Code.RcIns`). Each output declaration has the
name and parameters of an input declaration, and code only if that one has code
(`explicitRc_decl_of`).
-/

namespace Lean.Compiler.LCNF.ExplicitRcModel

open Sem

variable {P : Name → Prop}

theorem Code.RcIns.nullaryIn
    (hB : ∀ f fB, (f, fB) ∈ borrowedVariants → P f → P fB)
    {c c' : Code .impure} (h : Code.RcIns c c')
    : Code.NullaryIn P c → Code.NullaryIn P c' := by
  refine h.allH
    (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial)
    (fun _ _ _ v v' hr hn g as hh hv has => ?_)
    (fun _ _ _ _ _ _ _ => id)
  rcases hr with rfl | ⟨f, fB, _, _, _, hm, rfl, rfl⟩
  · exact hn g as hh hv has
  · cases hv; exact hB f g hm (hn f _ _ rfl has)

/--
`explicitRc` keeps `Code.NullaryIn P` if the borrowing variants of array accesses satisfy `P`.
-/
public theorem explicitRc_nullaryIn
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (hrun : ExplicitRcSpec.Runs decls ctx s decls' s')
    (hpre : ∀ decl ∈ decls, Decl.RcPre s.sigs decl)
    (hjps : ∀ decl ∈ decls, Decl.JpsInLCtx s.lctx decl)
    (hB : ∀ f fB, (f, fB) ∈ borrowedVariants → P f → P fB)
    (hin : ∀ decl ∈ decls, ∀ c, decl.value = .code c → Code.NullaryIn P c)
    : ∀ decl ∈ decls', ∀ c, decl.value = .code c → Code.NullaryIn P c := by
  intro d' hd' c' hv'
  obtain ⟨d, hd, f, rfl, hf⟩ := (explicitRc_run_rcIns hrun hpre hjps).2 d' hd'
  cases hv : d.value with
  | extern e => simp [hv, DeclValue.mapCode] at hv'
  | code c =>
    simp only [hv, DeclValue.mapCode, DeclValue.code.injEq] at hv'
    subst hv'
    exact Code.RcIns.nullaryIn hB (hf c hv) (hin d hd c hv)

public theorem explicitRc_decl_of
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (hrun : ExplicitRcSpec.Runs decls ctx s decls' s')
    (hpre : ∀ decl ∈ decls, Decl.RcPre s.sigs decl)
    (hjps : ∀ decl ∈ decls, Decl.JpsInLCtx s.lctx decl)
    : ∀ decl' ∈ decls', ∃ decl ∈ decls,
      decl'.name = decl.name ∧ decl'.params = decl.params
        ∧ ((∃ c, decl'.value = .code c) → ∃ c, decl.value = .code c) := by
  intro d' hd'
  obtain ⟨d, hd, f, rfl, -⟩ := (explicitRc_run_rcIns hrun hpre hjps).2 d' hd'
  refine ⟨d, hd, rfl, rfl, fun ⟨c', hv'⟩ => ?_⟩
  cases hv : d.value with
  | code c => exact ⟨c, rfl⟩
  | extern e => simp [hv, DeclValue.mapCode] at hv'

end Lean.Compiler.LCNF.ExplicitRcModel
