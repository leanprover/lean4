module
import Lean
import all Lean.Meta.ExprDefEq

/-! Exercise repeated core reduction checks with changed arguments and a reducible head. -/

open Lean Meta

def bump (n : Nat) := Nat.succ n

run_meta do
  let zero := mkNatLit 0
  let one := mkNatLit 1
  let succ := mkConst ``Nat.succ
  let nat := mkConst ``Nat
  let bump := mkConst ``bump
  let s := mkApp succ zero
  discard <| whnfCore s
  unless ← noCoreReduction s do throwError "expected a cached constructor"
  let x ← mkFreshExprMVar nat
  let sx := mkApp succ x
  unless (← isExprDefEqAuxImpl s sx) && (← instantiateMVars x) == zero do
    throwError "failed to assign a constructor argument"
  unless ← isExprDefEqAuxImpl (mkApp bump zero) sx do
    throwError "failed to unfold a definition"
  if ← isExprDefEqAuxImpl s (mkApp succ one) then
    throwError "identified different constructor fields"
  let y ← mkFreshExprMVar nat
  let f ← mkFreshExprMVar (← mkArrow nat nat)
  let fy := mkApp f y
  if ← noCoreReduction fy then throwError "accepted a metavariable head"
  f.mvarId!.assign (mkLambda `n .default nat (mkApp succ (mkBVar 0)))
  unless (← isExprDefEqAuxImpl fy s) && (← instantiateMVars y) == zero do
    throwError "failed to reduce an assigned head"
  let proj := mkProj ``Prod 0 (mkApp4 (mkConst ``Prod.mk [1, 1]) nat nat s zero)
  if ← noCoreReduction proj then throwError "accepted a projection"
  unless ← isExprDefEqAuxImpl proj s do throwError "failed to reduce a projection"

run_meta do
  let nat := mkConst ``Nat
  let x := mkApp (mkConst ``Nat.succ) (mkNatLit 3)
  let pair := mkApp4 (mkConst ``Prod.mk [1, 1]) nat nat x (mkNatLit 1)
  let p := mkProj ``Prod 0 pair
  let redex := mkApp (mkLambda `n .default nat (mkBVar 0)) x
  discard <| whnfCore x
  unless ← noCoreReduction x do throwError "expected cached head"
  for y in [p, redex] do
    let (a, b) ← whnfCoreAtDefEq x y true false
    let (c, d) ← whnfCoreAtDefEq y x false true
    unless a == x && b == x && c == x && d == x do throwError "one-sided reduction"
