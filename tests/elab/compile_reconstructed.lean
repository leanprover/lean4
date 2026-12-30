module
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil

/-! Check that returning unchanged fields in the same constructor avoids a fresh allocation. -/

open Lean Compiler LCNF
set_option compiler.postponeCompile false

public inductive Answer where
  | good (x : Nat)
  | bad (x y : Nat)
  | other (x y : Nat)

public def changeGood (v : Answer) : Answer :=
  match v with
  | .good x => .good (x + 1)
  | .bad x y => .bad x y
  | .other x y => .other x y

public def rearrangeBad (v : Answer) : Answer :=
  match v with
  | .good x => .good x
  | .bad x y => .bad y x
  | .other x _ => .bad x x

set_option compiler.unboxResults false in
public def applyTest (readIt : IO Nat) : IO Bool := do
  return (← readIt) < 17

run_meta do
  let emit := fun n => do
    let (decls, _) ← collectUsedDecls #[n]
    emitCForDecls (← getMainModule) (decls.map (·.name))
  let c ← emit ``changeGood
  if c.contains "lean_alloc_ctor(1, 2, 0)" || c.contains "lean_alloc_ctor(2, 2, 0)" then
    throwError "rebuilt an unchanged constructor"
  unless (← emit ``rearrangeBad).contains "lean_alloc_ctor(1, 2, 0)" do
    throwError "forwarded a changed constructor"
  let c ← emit ``applyTest
  if c.contains "lean_alloc_ctor(1, 1, 0)" then throwError "rebuilt an error result"
