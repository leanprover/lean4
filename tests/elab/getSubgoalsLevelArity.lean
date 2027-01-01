module

import Lean

/-!
Verify that `Meta.SynthInstance.getSubgoals` validates constant universe-level arities across both
`freshLevels := false` and `freshLevels := true` paths, matching `inferType`.
-/

open Lean Meta SynthInstance

def expectBadLevels (inst : Instance) : MetaM Unit := do
  let lctx ← getLCtx
  let localInsts ← getLocalInstances
  try
    discard <| getSubgoals lctx localInsts #[] inst
  catch ex =>
    let msg ← ex.toMessageData.toString
    unless msg.contains "incorrect number of universe levels" do
      throwError "unexpected error: {msg}"
    return
  throwError "expected `incorrect number of universe levels` for {inst.val} (freshLevels := {inst.freshLevels})"

run_meta do
  for fresh in [false, true] do
    expectBadLevels { val := .const ``List.nil [], synthOrder := #[], freshLevels := fresh }
    expectBadLevels { val := .const ``Nat.zero [Level.zero], synthOrder := #[], freshLevels := fresh }
  let lctx ← getLCtx
  let localInsts ← getLocalInstances
  let rMono ← getSubgoals lctx localInsts #[] { val := .const ``Nat.zero [], synthOrder := #[], freshLevels := false }
  unless Expr.equal rMono.instTypeBody (.const ``Nat []) do
    throwError "unexpected monomorphic instTypeBody: {rMono.instTypeBody}"
  let rPoly ← getSubgoals lctx localInsts #[] { val := .const ``List.nil [Level.zero], synthOrder := #[], freshLevels := true }
  let lvls := rPoly.instVal.getAppFn.constLevels!
  unless lvls.length == 1 && lvls.head!.isMVar do
    throwError "expected fresh level mvar in {rPoly.instVal}"
