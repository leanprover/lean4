module
import Lean

/-!
Check the cost of comparing nested inductive applications and exercise the argument,
universe, rollback and transparency checks that still apply under a shared head.
-/

open Lean Meta

def aliasNat := Nat

run_meta do
  let nat := mkConst ``Nat
  let list := mkConst ``List [0]
  let nest := Nat.iterate (mkApp list) 80
  let a := nest nat
  let b := nest (mkConst ``aliasNat)
  let start ← IO.getNumHeartbeats
  guard (← isDefEq a b)
  if (← IO.getNumHeartbeats) - start > 5000 then
    throwError "unexpected work comparing nested inductive applications"
  guard (!(← withReducible <| isDefEq a b))

run_meta do
  let m ← mkFreshExprMVar (mkSort 1)
  let u ← mkFreshLevelMVar
  let a := mkApp (mkConst ``List [u]) m
  let b := mkApp (mkConst ``List [0]) (mkConst ``Nat)
  let saved ← Meta.saveState
  guard (← isDefEq a b)
  guard ((← instantiateMVars m) == mkConst ``Nat)
  guard ((← instantiateLevelMVars u) == .zero)
  saved.restore
  guard (← isDefEq a (mkApp (mkConst ``List [0]) (mkConst ``Bool)))
  guard (!(← isDefEq a b))
