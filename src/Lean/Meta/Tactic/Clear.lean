/-
Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Meta.Tactic.Util
import Init.Data.Nat.Order
import Init.Data.Order.Lemmas

public section

namespace Lean.Meta

/--
Erase the given free variable from the goal `mvarId`.
-/
def _root_.Lean.MVarId.clear (mvarId : MVarId) (fvarId : FVarId) : MetaM MVarId :=
  mvarId.withContext do
    mvarId.checkNotAssigned `clear
    let lctx ← getLCtx
    unless lctx.contains fvarId do
      throwTacticEx `clear mvarId m!"unknown variable '{mkFVar fvarId}'"
    let tag ← mvarId.getTag
    lctx.forM fun localDecl => do
      unless localDecl.fvarId == fvarId do
        if (← localDeclDependsOn localDecl fvarId) then
          throwTacticEx `clear mvarId m!"variable '{localDecl.toExpr}' depends on '{mkFVar fvarId}'"
    let mvarDecl ← mvarId.getDecl
    if (← exprDependsOn mvarDecl.type fvarId) then
      throwTacticEx `clear mvarId m!"target depends on '{mkFVar fvarId}'"
    let lctx := lctx.erase fvarId
    let localInsts ← getLocalInstances
    let localInsts := localInsts.erase fvarId
    let newMVar ← mkFreshExprMVarAt lctx localInsts mvarDecl.type MetavarKind.syntheticOpaque tag
    mvarId.assign newMVar
    pure newMVar.mvarId!

private partial def clearManyCore (mvarId : MVarId) (fvarIds : Array FVarId) (sorted : Bool) :
    MetaM MVarId := do
  if let #[fvarId] := fvarIds then return ← mvarId.clear fvarId
  mvarId.withContext do
    mvarId.checkNotAssigned `clear
    let mut lctx ← getLCtx
    for fvarId in fvarIds do
      unless lctx.contains fvarId do
        return ← splitBatch
      lctx := lctx.erase fvarId
    let toClear := Std.HashSet.ofArray fvarIds
    let target ← mvarId.getType
    if (← lctx.anyM fun decl => localDeclDependsOnPred decl toClear.contains) ||
        (← dependsOnPred target toClear.contains) then
      return ← splitBatch
    let localInsts := (← getLocalInstances).eraseAll toClear.contains
    let newMVar ← mkFreshExprMVarAt lctx localInsts target .syntheticOpaque (← mvarId.getTag)
    mvarId.assign newMVar
    return newMVar.mvarId!
where
  -- Bisect a failing batch in reverse context order to recover the first error and its
  -- goal state. Only the half containing the error needs to be split again.
  splitBatch : MetaM MVarId := do
    let ids ← if sorted then pure fvarIds else sortFVarIds fvarIds
    let mid := ids.size / 2
    let goal ← clearManyCore mvarId (ids.extract mid ids.size) true
    clearManyCore goal (ids.extract 0 mid) true

/--
Erase the given free variables from the goal. The variables may be given in any order
and may depend on each other. Neither the target nor any remaining declaration may
depend on them.
-/
def _root_.Lean.MVarId.clearMany (mvarId : MVarId) (fvarIds : Array FVarId) : MetaM MVarId :=
  if fvarIds.isEmpty then pure mvarId else clearManyCore mvarId fvarIds false

/--
Try to erase the given free variable from the goal `mvarId`. It is no-op if the free variable
cannot be erased due to forward dependencies.
-/
def _root_.Lean.MVarId.tryClear (mvarId : MVarId) (fvarId : FVarId) : MetaM MVarId :=
  mvarId.clear fvarId <|> pure mvarId

/--
Try to clear the given fvars from the local context.

The fvars must be given in the order they appear in the local context.

See also `tryClearMany'` which takes care of reordering internally,
and returns the cleared hypotheses along with the new goal.
-/
def _root_.Lean.MVarId.tryClearMany (mvarId : MVarId) (fvarIds : Array FVarId) : MetaM MVarId := do
  fvarIds.foldrM (init := mvarId) fun fvarId mvarId => mvarId.tryClear fvarId

/--
Try to clear the given fvars from the local context. Returns the new goal and
the hypotheses that were cleared.

Does not require the `hyps` to be given in the order in which they
appear in the local context.
-/
def _root_.Lean.MVarId.tryClearMany' (goal : MVarId) (fvarIds : Array FVarId) :
    MetaM (MVarId × Array FVarId) :=
  goal.withContext do
    let fvarIds := (← getLCtx).sortFVarsByContextOrder fvarIds
    fvarIds.foldrM (init := (goal, Array.mkEmpty fvarIds.size))
      fun h (goal, cleared) => do
        let goal' ← goal.tryClear h
        let cleared := if goal == goal' then cleared else cleared.push h
        return (goal', cleared)

end Lean.Meta
