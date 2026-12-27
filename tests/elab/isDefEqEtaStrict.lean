module
import Lean

/-!
Check the eta shortcut for definitional equality in both argument orders.
A non-lambda is its own non-strict eta expansion, while a genuine expansion
may introduce one or several binders.
-/

open Lean Meta

run_meta do
  let nat := mkConst ``Nat
  let add := mkConst ``Nat.add
  let one := mkRawNatLit 1
  let left := mkApp add one
  let right := mkApp add (mkRawNatLit 2)
  let lam (e : Expr) := mkLambda `x .default nat e
  let single := lam (mkApp left (mkBVar 0))
  let double := lam (lam (mkApp2 add (mkBVar 1) (mkBVar 0)))
  let swapped := lam (lam (mkApp2 add (mkBVar 0) (mkBVar 1)))
  guard (left.etaExpanded? == some left && left.etaExpandedStrict?.isNone)
  guard (single.etaExpandedStrict? == some left)
  guard (double.etaExpandedStrict? == some add)
  guard swapped.etaExpandedStrict?.isNone
  for swap in [false, true] do
    let eq (a b : Expr) := if swap then isDefEq b a else isDefEq a b
    guard (← eq left left)
    guard (!(← eq left right))
    guard (← eq left single)
    guard (← eq add double)
    guard (!(← eq add swapped))
    let m ← mkFreshExprMVar (← mkArrow nat nat)
    let expanded := lam (mkApp m (mkBVar 0))
    guard (← eq m expanded)
    guard (!(← m.mvarId!.isAssigned))
