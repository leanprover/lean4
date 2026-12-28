module
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil

/-! Check local nullable workers with a mixture of fresh and borrowed results. -/

set_option compiler.postponeCompile false

@[noinline] public def mixChoice (b : Bool) (x : Nat) (other : Option Nat) : Option Nat :=
  if b then some x else other

public def getResult (b : Bool) (x : Nat) (other : Option Nat) : Nat :=
  if let some a := mixChoice b x other then a + 1 else 0

public def keep (b : Bool) (x : Nat) (other : Option Nat) := mixChoice b x other

open Lean Compiler LCNF

run_meta do
  let emit := fun n => do
    let (decls, _) ← collectUsedDecls #[n]
    emitCForDecls (← getMainModule) (decls.map (·.name))
  let c ← emit ``getResult
  unless c.contains " = l_mixChoice___nullable(" do
    throwError "missed fresh branch"
  if (← emit ``keep).contains "___nullable(" then
    throwError "unwrapped an escaping value"
