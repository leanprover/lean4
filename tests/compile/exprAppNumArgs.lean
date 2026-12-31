module
import Lean.Expr

/-!
Check `Expr.getAppNumArgs` on shared application spines, including a metadata boundary
and a length that exceeds the cached expression depth.
-/

open Lean

@[noinline] def arityVia (count : Expr → Nat) (e : Expr) : Nat := count e

@[noinline] def check (n : Nat) : IO Unit := do
  let a := mkApp (mkConst `f) (mkConst `a)
  let base := mkMData {} a
  let mut e := base
  for _ in [:n] do
    e := mkApp e a
  unless e.getAppNumArgs == n && arityVia Expr.getAppNumArgs e == n do
    throw <| IO.userError "incorrect arity"
  unless (mkApp e e).getAppNumArgs == n+1 && e.getAppFn == base && e.getAppNumArgs' == n+1 do
    throw <| IO.userError "application head or metadata boundary"
  unless e.getAppArgs.size == n && e.getAppNumArgs == n do
    throw <| IO.userError "application spine was not preserved"

public def main : IO Unit := do
  for n in [0, 1, 2, 3, 31, 255, 256, 257, 8192, 65536] do
    check n
