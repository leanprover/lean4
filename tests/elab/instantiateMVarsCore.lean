module
import Lean
import all Lean.MetavarContext

/-!
Check that pure and monadic instantiation agree on both the expression and the metavariable
context. Normalizing assignments can update both expression and universe metavariables.
-/

open Lean Meta

example (ctx : MetavarContext) (e : Expr) :
    instantiateMVarsCore ctx e = (instantiateExprMVarsImp ctx e).swap := by
  rfl

example (ctx : MetavarContext) (e : Expr) (h : e.hasMVar) :
    (instantiateMVars (m := StateM MetavarContext) e).run ctx = instantiateMVarsCore ctx e := by
  simp [instantiateMVars, h, instantiateMVarsCore, instantiateExprMVars]
  rfl

run_meta do
  let u ← mkFreshLevelMVar
  let v ← mkFreshLevelMVar
  let x ← mkFreshExprMVar (mkSort (.succ u))
  let y ← mkFreshExprMVar (mkSort (.succ u))
  x.mvarId!.assign y
  y.mvarId!.assign (mkSort u)
  assignLevelMVar u.mvarId! v
  assignLevelMVar v.mvarId! 1
  let ctx ← getMCtx
  let (e, ctx') := instantiateMVarsCore ctx x
  unless e == mkSort 1 && ctx'.eAssignment.find? x.mvarId! == some e &&
      ctx'.lAssignment.find? u.mvarId! == some 1 do
    throwError "missing normalized assignments"
  unless ctx.eAssignment.find? x.mvarId! == some y && ctx.lAssignment.find? u.mvarId! == some v do
    throwError "modified the input context"
  unless (← instantiateMVars x) == e && (← getExprMVarAssignment? x.mvarId!) == some e &&
      (← getLevelMVarAssignment? u.mvarId!) == some 1 do
    throwError "monadic instantiation lost an update"
