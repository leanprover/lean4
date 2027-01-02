module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.PushProj.Pass
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.KeepsStore
import all Lean.Compiler.LCNF.Basic
import all Verif.VerifiedLcnfImpure.Base.CompilerM

/-!
`pushProj` keeps the store (`pushProj_storeEq`): it only changes the local context, the name
generator and the binder name index.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.PushProjSpec

open CompilerM

theorem Code.pushProj_keepsStore (sinkPaps : Bool)
    : ∀ (c : Code .impure) (fuel : Nat), KeepsStore (LCNF.Code.pushProj c sinkPaps fuel) := by
  apply LCNF.Code.pushProj.induct (sinkPaps := sinkPaps)
    (motive1 := fun c decls fuel => KeepsStore (LCNF.Code.pushProj.go sinkPaps c decls fuel))
    (motive2 := fun c decls fuel => KeepsStore (LCNF.Cases.pushProjs c decls sinkPaps fuel))
    (motive3 := fun c fuel => KeepsStore (LCNF.Code.pushProj c sinkPaps fuel))
  case case3 =>
    intro decls fuel decl k ihv ihk
    rw [LCNF.Code.pushProj.go]
    exact KeepsStore.bind ihv fun _ =>
      KeepsStore.bind (KeepsStore.bind (KeepsStore.modifyLCtx _) fun _ => KeepsStore.pure _)
        fun _ => ihk _
  case case16 =>
    intro c decls fuel ih
    rw [LCNF.Cases.pushProjs]
    simp only []
    have hfp
        : (if sinkPaps then decls.findIdx (fun
            | .let d => (d.value matches .pap ..)
            | _ => false) else decls.size)
          = firstPapIdx sinkPaps decls := by
      unfold firstPapIdx
      split
      · congr 1
      · rfl
    erw [hfp]
    have hgo :=
      pushProjs_go_eq sinkPaps _ decls rfl (c.alts.map fun _ => #[])
        (c.alts.map (·.getCode.collectUsed)) #[] (({} : FVarIdHashSet) |>.insert c.discr)
        (firstPapIdx sinkPaps decls) true c.alts (by simp)
    rw [attachAlts_empty] at hgo
    rw [hgo]
    refine KeepsStore.bind (KeepsStore.pure _) fun _ => ?_
    split
    · rw [Array.mapMonoM_eq_mapM]
      refine KeepsStore.bind (KeepsStore.mapM _ fun alt _ => ?_) fun _ => KeepsStore.pure _
      rw [Alt.mapCodeM_eq]
      exact KeepsStore.bind (ih alt) fun _ => KeepsStore.pure _
    · exact KeepsStore.throwError_ _
  case case17 =>
    intro code fuel ih
    rw [LCNF.Code.pushProj]
    exact ih
  all_goals
    intros
    rw [LCNF.Code.pushProj.go]
    first | assumption | exact KeepsStore.pure _

theorem Decl.pushProj_keepsStore (sinkPaps : Bool) (d : Decl .impure)
    : KeepsStore (LCNF.Decl.pushProj sinkPaps d) := by
  unfold LCNF.Decl.pushProj DeclValue.mapCodeM
  refine KeepsStore.bind ?_ fun _ => KeepsStore.internalize _ _ _
  split
  · exact KeepsStore.bind (Code.pushProj_keepsStore sinkPaps _ _) fun _ => KeepsStore.pure _
  · exact KeepsStore.pure _

end Lean.Compiler.LCNF.PushProjSpec

namespace Lean.Compiler.LCNF

theorem pushProj_storeEq
    {occurrence : Nat} {d d' : Array (Decl .impure)} {ctx : CompilerM.Context}
    {s s' : CompilerM.State} (h : (pushProj occurrence).run d ctx s = .ok (d', s'))
    : StoreEq s s' := by
  unfold pushProj at h
  rw [Pass.mkPerDeclaration_run] at h
  exact CompilerM.KeepsStore.mapM _
    (fun x _ =>
      CompilerM.KeepsStore.bind (CompilerM.KeepsStore.pure _) fun _ =>
        PushProjSpec.Decl.pushProj_keepsStore (occurrence == 0) x)
    ctx s d' s' h

end Lean.Compiler.LCNF
