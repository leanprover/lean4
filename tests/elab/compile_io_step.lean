module
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil

/-! Transfer fresh success payloads while retaining the failure path for local IO calls. -/

set_option compiler.postponeCompile false

@[noinline] public def checked (n : Nat) : IO Nat := do
  if n == 0 then throw <| IO.userError "zero"
  return n+1

public def increment (n : Nat) : IO Bool := do
  return (← checked n) > 3

public def escape (n : Nat) : IO Nat := checked n

open Lean Compiler LCNF

run_meta do
  let emit := fun n => do
    let (decls, _) ← collectUsedDecls #[n]
    emitCForDecls (← getMainModule) (decls.map (·.name))
  unless (← emit ``increment).contains " = l_checked___step(" do
    throwError "missing fallible call worker"
  if (← emit ``escape).contains " = l_checked___step(" then
    throwError "escaping IO result"
