module
import Lean
import all Lean.Meta.ExprDefEq

/-! Exercise the quick equality test on patterns, metadata, eta expansions and metavariables. -/

open Lean Meta

run_meta do
  let fn := mkConst ``Nat.succ
  let a := mkApp fn (mkNatLit 2)
  let b := mkApp fn (mkNatLit 3)
  let annotated := mkPatternWithRef (mkInaccessible a) .missing
  let marked := mkAnnotation `other a
  let eta := mkLambda `x .default (mkConst ``Nat) (mkApp fn (mkBVar 0))
  for (x, y) in [(a, a), (a, annotated), (annotated, a), (eta, fn), (fn, eta)] do
    unless (← isDefEqQuick x y) == .true do throwError "failed to identify {x} and {y}"
  for (x, y) in [(a, b), (a, marked), (marked, a), (annotated, b)] do
    unless (← isDefEqQuick x y) == .undef do throwError "unexpected decision on {x} and {y}"
  let m ← mkFreshExprMVar (← inferType fn)
  m.mvarId!.assign fn
  unless (← isDefEqQuick (mkApp m (mkNatLit 2)) a) == .true do
    throwError "assigned head ignored"
