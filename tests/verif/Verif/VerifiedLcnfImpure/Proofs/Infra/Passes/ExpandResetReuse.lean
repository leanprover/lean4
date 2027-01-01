module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CompilerM
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Basic
public import Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcTypedTok
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureRefines
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.CoalesceRC.Spec
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Correct
public import Verif.VerifiedLcnfImpure.Passes.ExpandResetReuse
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Decl
import all Lean.Compiler.LCNF.Basic

/-!
The `expandResetReuse` pass (`expandResetReuse_correct`): on well-formed input typed in the
ownership typing `RcTyped` that satisfies its syntactic precondition (`ExpandInputOk`), the output
is well-formed and typed in `RcTypedTok`, keeps the store (`StoreEq`), the signatures of the
declarations and the calls without arguments, leaves the name generator fresh, preserves
`Decl.IndicesInBounds` (when resets have `n ≤ UInt32.size`) and `CoalSpec.Decl.DecsDead`, and
refines the input at the Impure level.
-/

@[expose] public section

namespace Lean.Compiler.LCNF

open Sem

/--
The facts that `expandResetReuse` establishes about its output `d'` and state `s'` for the input
`d` in the state `s`, with the code typed in `RcTypedTok` for the signatures `S`.
-/
structure ExpandResetReuseOut
    (S : Sigs) (d : Array (Decl .impure)) (s : CompilerM.State) (d' : Array (Decl .impure))
    (s' : CompilerM.State)
    : Prop where
  wf : Decls.WF d'
  impureTypesKnown : ∀ x ∈ d', Decl.ImpureTypesKnown x
  store : StoreEq s s'
  typed : ∀ x ∈ d', Decl.RcTypedTok S x
  sigsKept : SigsKept d d'
  nullaryIn : ∀ P, Decls.NullaryIn P d → Decls.NullaryIn P d'
  refines : ∀ sig, Impure.Refines sig (fun _ => True) d d'
  ngenFresh : ∀ x ∈ d', NGenFresh s'.ngen x

theorem expandResetReuse_correct
    {S : Sigs} {d d' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h : expandResetReuse.run d ctx s = .ok (d', s')) (hwf : Decls.WF d) (hin : ExpandInputOk d s)
    (hty : ∀ x ∈ d, Decl.RcTyped S x)
    : ExpandResetReuseOut S d s d' s' := by
  obtain ⟨hrel, hst, hng'⟩ :=
    ERSpec.expandResetReuse_run_rel_ngen h hwf hin.lets hin.ngen hin.incsPos hin.resetDecsOne
  have hmem : ∀ x' ∈ d', ∃ x ∈ d, ERSpec.DeclOut (ERSpec.lvOf s.lctx) x x' := fun x' hx' => by
    obtain ⟨x, hx, hout⟩ := ERSpec.listRel_mem hrel x' (Array.mem_toList_iff.2 hx')
    exact ⟨x, Array.mem_toList_iff.1 hx, hout⟩
  have href :=
    ERSpec.expandResetReuse_refines h hwf hin.lets hin.ngen hin.reuseCoveredW hin.setsUnprojected
      hin.incsPos hin.resetDecsOne hin.tokOk
  obtain ⟨hwf', htk'⟩ :=
    ERSpec.expandResetReuse_wf h hwf hin.impureTypesKnown hin.lets hin.ngen hin.incsPos
      hin.resetDecsOne
  refine ⟨
    hwf',
    htk',
    hst,
    ERSpec.expandResetReuse_rcTypedTok h hwf hin.lets hin.ngen hty hin.reuseUnannotated
      hin.resetsSized hin.reusesObject hin.incsPos hin.resetDecsOne,
    ⟨ERSpec.listRel_declOut_map _ (fun _ _ => rfl) hrel, fun x' hx' ⟨hsz, c', hv'⟩ => ?_⟩,
    fun P hP x' hx' => ?_,
    fun sig => ⟨fun Δ _ => href sig Δ⟩,
    hng'
  ⟩
  · obtain ⟨x, hx, v, rfl, hv⟩ := hmem x' hx'
    simp only at hsz hv' ⊢
    subst hv'
    refine ⟨x, hx, rfl, hsz, ?_⟩
    cases hc : x.value with
    | extern e => rw [hc] at hv; cases hv
    | code c => exact ⟨c, rfl⟩
  · obtain ⟨x, hx, hout⟩ := hmem x' hx'
    exact Decl.all_iff.1 (hout.allH (ERSpec.inserted_nullaryIn P) trivial
      (Decl.all_iff.2 (hP x hx)))

theorem expandResetReuse_ngen
    {d d' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h : expandResetReuse.run d ctx s = .ok (d', s')) (hwf : Decls.WF d) (hin : ExpandInputOk d s)
    : ∀ x' ∈ d', NGenFresh s'.ngen x' :=
  (ERSpec.expandResetReuse_run_rel_ngen h hwf hin.lets hin.ngen hin.incsPos hin.resetDecsOne).2.2

theorem expandResetReuse_indicesInBounds
    {d d' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h : expandResetReuse.run d ctx s = .ok (d', s')) (hwf : Decls.WF d) (hin : ExpandInputOk d s)
    (hib : ∀ x ∈ d, Decl.IndicesInBounds x)
    (hrib : ∀ x ∈ d, Decl.ResetsInBounds x)
    : ∀ x' ∈ d', Decl.IndicesInBounds x' := by
  have hrel :=
    (ERSpec.expandResetReuse_run_rel h hwf hin.lets hin.ngen hin.incsPos hin.resetDecsOne).1
  intro x' hx'
  obtain ⟨x, hx, hout⟩ := ERSpec.listRel_mem hrel x' (Array.mem_toList_iff.2 hx')
  have hx := Array.mem_toList_iff.1 hx
  exact hout.indicesInBounds (hib x hx) (hrib x hx)

theorem expandResetReuse_decsDead
    {d d' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h : expandResetReuse.run d ctx s = .ok (d', s')) (hwf : Decls.WF d) (hin : ExpandInputOk d s)
    (hdd : ∀ x ∈ d, CoalSpec.Decl.DecsDead x)
    : ∀ x' ∈ d', CoalSpec.Decl.DecsDead x' := by
  have hrel :=
    (ERSpec.expandResetReuse_run_rel h hwf hin.lets hin.ngen hin.incsPos hin.resetDecsOne).1
  intro x' hx'
  obtain ⟨x, hx, hout⟩ := ERSpec.listRel_mem hrel x' (Array.mem_toList_iff.2 hx')
  have hx := Array.mem_toList_iff.1 hx
  refine hout.decsDead (hwf.decls x hx) (fun c hv => ?_) (hdd x hx)
  have hl := hin.lets x hx
  unfold ERSpec.Decl.LetsInLCtx at hl
  rw [hv] at hl
  exact hl.2

end Lean.Compiler.LCNF
