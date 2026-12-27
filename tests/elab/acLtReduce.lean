module
import Lean

/-!
Check ordered rewriting with repeated subterms, reducible definitions and
loose bound variables. A reduction result must stay local to its comparison.
-/

open Lean Meta

abbrev wrap (n : Nat) : Nat := n
opaque pair : Nat → Nat → Nat

run_meta do
  let nat := mkConst ``Nat
  let mk (x y : Expr) := mkApp2 (mkConst ``pair) x y
  let w (e : Expr) := mkApp (mkConst ``wrap) e
  withLocalDeclD `x nat fun x => withLocalDeclD `y nat fun y => do
    let a := mk x y
    let b := mk y x
    let lhs := mk (w a) (w a)
    let rhs := mk (w b) (w a)
    for mode in [ACLt.ReduceMode.reduceSimpleOnly, .reduce] do
      guard ((← acLt lhs rhs mode) == (← acLt (mk a a) (mk b a)))
      guard ((← acLt rhs lhs mode) == (← acLt (mk b a) (mk a a)))
      guard (!(← acLt (w a) a mode))
      guard (!(← acLt a (w a) mode))
      let lam (e : Expr) := mkLambda `z .default nat (mk e (.bvar 0))
      guard ((← acLt (lam a) (lam b) mode) == (← acLt (lam a) (lam b)))
      let m ← mkFreshExprMVar nat
      guard (← acLt x (w m) mode)
      m.mvarId!.assign x
      guard (!(← acLt x (w m) mode))

example (a b c : Nat) : (a + b) + (c + a) = (a + c) + (a + b) := by
  simp only [Nat.add_comm, Nat.add_left_comm]
