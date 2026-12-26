module

import Lean

/-! Test native interpreter calls with owned, borrowed, erased, and unboxed arguments. -/

open Lean

@[noinline] private def fromNames (a b : Name) : Expr :=
  mkApp (mkConst a) (mkConst b)

@[noinline] private def checkNames (a b : Name) : Bool :=
  a == b

@[noinline] private def floatOps (x y : Float) : Float × Float × Bool :=
  (x + y, x / y, x < y)

@[noinline] private def unary (x : Float) : Float :=
  x.sqrt

@[noinline] private def scalarArgs (x y : UInt32) : UInt32 × Bool :=
  (x + y, x == y)

@[noinline] private def reversed (xs : List String) : List String :=
  xs.reverse

public def main (args : List String) : IO Unit := do
  let s := toString args.length
  let a := ("first" ++ s).toName
  let b := ("last" ++ s).toName
  let e := fromNames a b
  unless e.isApp && e.appFn!.isConstOf a && e.appArg!.isConstOf b do
    throw <| IO.userError "owned arguments"
  unless checkNames a a && !checkNames a b do
    throw <| IO.userError "borrowed names"
  unless floatOps 7.5 2.5 == (10.0, 3.0, false) && unary 9 == 3 do
    throw <| IO.userError "floating-point operations"
  unless scalarArgs 0xffffffff 1 == (0, false) && scalarArgs 5 5 == (10, true) do
    throw <| IO.userError "32-bit arithmetic"
  unless reversed [s, "x"] == ["x", s] do
    throw <| IO.userError "polymorphic call"
