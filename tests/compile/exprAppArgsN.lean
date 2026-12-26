module
import Lean.Expr

/-!
Check `Expr.getAppArgsN` and `Expr.getBoundedAppArgs` on shared and fresh applications: argument
order, a prefix that is itself an application, the cases with zero and with all arguments, and a
bound larger than the number of arguments.
-/

open Lean

@[noinline] def collectVia (collect : Expr → Nat → Array Expr) (e : Expr) (n : Nat) := collect e n

@[noinline] def collectFresh (args : Array Expr) (n : Nat) : Array Expr :=
  (mkAppN (mkConst `f) args).getAppArgsN n

public def main : IO Unit := do
  let a := mkApp (mkConst `g) (mkConst `a)
  let head := mkMData {} a
  unless (head.getAppArgsN 0).push a == #[a] && a.getAppArgsN 1 == #[mkConst `a] do
    throw <| IO.userError "incorrect result for small applications"
  for total in [0, 1, 2, 3, 31, 32, 257, 8192] do
    let args := (Array.range total).map fun i => if i % 3 == 0 then a else mkBVar i
    let e := mkAppN head args
    for n in [0, 1, 2, total / 2, total] do
      if n ≤ total then
        let expected := args.extract (total - n) total
        unless e.getAppArgsN n == expected && collectFresh args n == expected &&
            collectVia Expr.getAppArgsN e n == expected do
          throw <| IO.userError s!"incorrect arguments for {n} of {total}"
    for maxArgs in [0, 1, total / 2, total, total + 1, 2 * total + 3] do
      let expected := args.extract (total - min maxArgs total) total
      unless e.getBoundedAppArgs maxArgs == expected do
        throw <| IO.userError s!"incorrect bounded arguments for {maxArgs} of {total}"
    unless e.getAppArgs == args && e.getAppFn == head do
      throw <| IO.userError "shared application modified"
