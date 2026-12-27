module
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil

/-! Test allocation-free matching of a fresh option and the fallback for aliased results. -/

set_option compiler.postponeCompile false

@[noinline] public def lookupValue (b : Bool) (x : @& Nat) : Option Nat :=
  if b then some x else none

public def useValue (b : Bool) (x : @& Nat) : Nat :=
  if let some y := lookupValue b x then y else 1

@[noinline] public def maybeShared (b : Bool) (p : Option Nat) : Option Nat :=
  if b then some 42 else p

public def useShared (b : Bool) (p : Option Nat) : Nat :=
  if let some y := maybeShared b p then y else 1

public def keepValue (b : Bool) (x : @& Nat) := lookupValue b x

open Lean Compiler LCNF

run_meta do
  let emit := fun n => do
    let (decls, _) ← collectUsedDecls #[n]
    emitCForDecls (← getMainModule) (decls.map (·.name))
  let c ← emit ``useValue
  unless c.contains " = l_lookupValue___nullable(" && !c.contains "lean_is_exclusive(" do
    throwError "expected caller to receive the payload directly"
  for n in [``useShared, ``keepValue] do
    if (← emit n).contains "___nullable(" then
      throwError "unexpected worker for shared or escaping result"
