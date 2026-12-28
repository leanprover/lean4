module

import Lean

/-!
Benchmark `MVarId.clearMany` on hypotheses whose types contain free variables. Also check the
case where only the first hypothesis is needed, so the error is reported after clearing
all the others.
-/

open Lean Meta

private def clearCost (n : Nat) (blocked : Bool) : MetaM Nat := do
  withLocalDeclD `x (mkConst ``Nat) fun x => do
  let mut t := x
  for _ in [:64] do
    t := mkApp (mkConst ``Nat.succ) t
  let ty ← mkEq x t
  withLocalDeclsDND (Array.replicate n (`h, ty)) fun hyps => do
  let target ← if blocked then mkEq hyps[0]! hyps[0]! else pure (mkConst ``Nat)
  let goal ← mkFreshExprMVar target
  let fvarIds := hyps.map (·.fvarId!)
  let start ← IO.getNumHeartbeats
  let result ← observing? <| goal.mvarId!.clearMany fvarIds
  let used := (← IO.getNumHeartbeats) - start
  if blocked then
    unless result.isNone do throwError "cleared a hypothesis used in the target"
    return used
  let some goal' := result | throwError "expected `clearMany` to succeed"
  let lctx := (← goal'.getDecl).lctx
  unless lctx.containsFVar x && hyps.all (!lctx.containsFVar ·) do
    throwError "unexpected context after `clear`"
  return used

run_meta do
  let n := if (← IO.getEnv "TEST_BENCH") == some "1" then 2000 else 100
  for blocked in [false, true] do
    let small ← clearCost n blocked
    let large ← clearCost (2 * n) blocked
    unless large ≤ 3 * small do
      throwError "doubling the number of hypotheses used {large} heartbeats after {small}"
