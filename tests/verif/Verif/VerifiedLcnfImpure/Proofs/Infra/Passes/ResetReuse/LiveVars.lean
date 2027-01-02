module

public import Verif.VerifiedLcnfImpure.Base.LiveVars
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CompilerM
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CollectUsed
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CompilerState
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.StateT
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.InternalizeProof
import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ForM
import all Verif.VerifiedLcnfImpure.Base.LiveVars
import all Lean.Compiler.LCNF.Basic
import all Lean.Exception
import all Init.Prelude
import Std.Data.HashSet.Lemmas
import Std.Data.HashMap.Lemmas

/-! A successful run of `Code.isFVarLiveIn` does not change the state (`Code.isFVarLiveIn_ro`). -/

set_option experimental.vcgen true

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF.ResetReuseProof

open Sem

private abbrev LAssn := Context → State → CompilerM.Context → CompilerM.State → Prop

theorem orM_eq {m : Type → Type} [Monad m] (x y : m Bool)
    : (x <||> y) = (do let b ← x; if b then pure true else y) := by
  simp only [orM]
  congr
  funext b
  cases b <;> rfl

@[spec]
private theorem visitVar_spec (x y : FVarId) {post : Bool → LAssn} {epost : Exception → Prop}
    : ⦃fun r st c s => post (y == x) r st c s⦄ Code.isFVarLiveIn.visitVar x y ⦃post; epost⦄ := by
  vcgen [Code.isFVarLiveIn.visitVar] with finish

@[spec]
private theorem markJpVisited_spec (jp : FVarId) {post : Unit → LAssn} {epost : Exception → Prop}
    : ⦃fun r st c s => post () r { st with visitedJps := st.visitedJps.insert jp } c s⦄
      Code.isFVarLiveIn.markJpVisited jp
      ⦃post; epost⦄ := by
  vcgen [Code.isFVarLiveIn.markJpVisited] with finish

@[spec]
private theorem panic_spec'
    {α : Type} [Inhabited α]
    (m d : String) (l c : Nat) (msg : String)
    {post : α → LAssn} {epost : Exception → Prop}
    : ⦃fun r st c s => post default r st c s⦄ (panicWithPosWithDecl m d l c msg : LiveM α) ⦃post; epost⦄ := by
  refine ⟨fun r st c s h => ?_⟩
  simp only [ReaderT.wp_apply_eq, StateTCompilerM.wp_apply]
  exact h

@[spec]
private theorem throwError_ro {α : Type} (msg : MessageData) {post : α → LAssn}
    : ⦃fun _ _ _ _ => True⦄ (throwError msg : LiveM α) ⦃post; fun _ => True⦄ := by
  refine ⟨fun r st c s _ => ?_⟩
  simp only [ReaderT.wp_apply_eq, StateTCompilerM.wp_apply]
  split
  · rename_i h
    revert h
    simp [Lean.throwError, ReaderT.run, AddErrorMessageContext.add, addMessageContext]
    intro he
    contradiction
  · trivial

private theorem go_ro (x : FVarId) (s₀ : CompilerM.State)
    : ∀ (c : Code .impure) (fuel : Nat),
      ⦃fun _ _ _ s => s = s₀⦄
      Code.isFVarLiveIn.go x c fuel
      ⦃fun _ _ _ _ s => s = s₀; fun _ => True⦄ := by
  intro c fuel
  induction c, fuel using Code.isFVarLiveIn.go.induct with
  | case6 fuel cs ih =>
    have ha :=
      List.anyM_inv cs.alts.toList (Code.isFVarLiveIn.go x ·.getCode fuel)
        (fun _ _ _ s => s = s₀)
        _
        fun a ha => ih a (Array.mem_toList_iff.1 ha)
    rw [Array.anyM_toList] at ha
    clear ih
    rw [Code.isFVarLiveIn.go]
    vcgen [orM] with finish
  | case7 fuel j args ih =>
    rw [Code.isFVarLiveIn.go]
    cases fuel with
    | zero => vcgen [orM] with finish
    | succ f =>
      have hgo := fun d => ih d
      simp only at hgo
      clear ih
      vcgen [orM] with finish
  | _ =>
    rw [Code.isFVarLiveIn.go]
    vcgen [orM] with finish

/-- A successful run of `Code.isFVarLiveIn` does not change the state. -/
@[spec]
public theorem Code.isFVarLiveIn_ro (c : Code .impure) (x : FVarId) {post : Bool → CompilerM.Assn}
    : ⦃fun ctx s => ∀ b, post b ctx s⦄ c.isFVarLiveIn x ⦃post; fun _ => True⦄ := by
  rw [CompilerM.triple_iff]
  intro ctx s hpost
  have h2 :=
    StateTCompilerM.run'_of_triple
      (InternalizeSpec.readerT_run_triple _ { targetSet := {x}, targetId := x }
        (go_ro x s c (s.lctx.funDecls .impure).size))
      {}
      (P' := fun _ s' => s' = s)
      (Q' := fun _ _ s' => s' = s)
      (fun _ _ hs => hs)
      (fun _ _ _ _ h => h)
  have := CompilerM.triple_iff.1 h2 ctx s rfl
  have heq
      : c.isFVarLiveIn x ctx s
        = StateT.run'
          (ReaderT.run (Code.isFVarLiveIn.go x c (s.lctx.funDecls .impure).size) {
            targetSet := {x}
            targetId := x
          })
          {} ctx s :=
    rfl
  rw [heq]
  split at this
  · subst_vars; exact hpost _
  · trivial

end Lean.Compiler.LCNF.ResetReuseProof
