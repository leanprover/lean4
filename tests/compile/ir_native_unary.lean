module
import Lean

/-! Exercise repeated calls from interpreted IR to native functions taking one object argument. -/

open Lean

@[noinline] private def scalar (e : Expr) := (e.hasFVar, e.hasMVar, e.approxDepth, e.hash)
@[noinline] private def objectResult (e : Expr) := e.getAppFn
@[noinline] private def pass (k : Expr → UInt64) (e : Expr) := k e

public def main (args : List String) : IO Unit := do
  let x := mkFVar ⟨(`x).num args.length⟩
  let y := mkMVar ⟨`m⟩
  let c := mkConst `Nat
  for _ in [:512] do
    let a := mkApp x c
    let b := mkApp c y
    unless scalar a == (true, false, a.approxDepth, hash a) &&
        scalar b == (false, true, b.approxDepth, hash b) &&
        objectResult a == x && objectResult b == c &&
        pass Expr.hash a == a.hash && pass Expr.hash b == b.hash do
      throw <| IO.userError "incorrect unary call"
