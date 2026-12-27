module
meta import Lean.Expr

/-! Exercise direct native calls with borrowed parameters and shared results from interpreted IR.
Also check closure calls and scalar arguments that require boxed entry points. -/

open Lean
meta section

@[noinline] def viaClosure (f : Expr → Expr) (x : Expr) : Expr := f x

@[noinline] def checkExpr (x : Expr) (n : Nat) : Bool := Id.run do
  let mut e := x
  for _ in [:n] do
    let head := e.getAppFn
    let next := mkApp head e
    if viaClosure Expr.getAppFn e != x || viaClosure Expr.getAppFn next != x then
      return false
    e := next
  return e.getAppFn == x && e.getAppNumArgs == 1 && e.appArg!.getAppFn == x

#guard checkExpr (mkConst `foo) 250

@[noinline] def checkString (s : String) (n : UInt64) : Bool :=
  let copy := s ++ s
  let u := n.toNat.toUInt64
  copy.length == 2 * s.length && n == u && (copy.dropEnd s.length).toString == s

#guard checkString "αβγ" 18446744073709551615
