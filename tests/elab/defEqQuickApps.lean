module
import Lean

/-! Exercise the quick application comparison with rigid, reducible and metavariable heads. -/

open Lean Meta

def mapId (n : Nat) := n
def mapId' (n : Nat) := mapId n

run_meta do
  let lhs := mkConst ``mapId
  let rhs := mkConst ``mapId'
  let x := mkNatLit 17
  let y := mkNatLit 42
  let t := mkApp lhs x
  let nat := mkConst ``Nat
  let check (a b : Expr) (r : Bool) := do
    unless (← isDefEq a b) == r do
      throwError "unexpected comparison for {a} and {b}"
  check t (mkApp lhs x) true
  check t (mkApp lhs y) false
  check t (mkApp rhs x) true
  check t x true
  check (mkApp (mkConst ``List [0]) nat) (mkApp (mkConst ``List [0]) (mkConst ``Bool)) false
  for rev in [true, false] do
    let m ← mkFreshExprMVar (← mkArrow nat nat)
    withLocalDeclD `a nat fun a => do
      let u := mkApp m a
      let v := mkApp lhs a
      if rev then check u v true else check v u true
      unless ← m.mvarId!.isAssigned do throwError "missed assignment"
      check (mkApp m x) t true
