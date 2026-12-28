module
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil

/-! Forward an unwrapped IO success when the caller would reset the result constructor. -/

set_option compiler.postponeCompile false

@[noinline] public def checked (n : Nat) : IO Nat := do
  if n == 0 then throw <| IO.userError "zero"
  return n+1

@[noinline] public def add (n : Nat) : IO Nat := do
  return (← checked n) + n

public def forward (n : Nat) : IO Nat := checked n

open Lean Compiler LCNF

run_meta do
  let emit := fun n => do
    let (decls, _) ← collectUsedDecls #[n]
    emitCForDecls (← getMainModule) (decls.map (·.name))
  unless (← emit ``add).contains " = l_checked___step(" do
    throwError "allocated a success result solely for reuse"
  if (← emit ``forward).contains " = l_checked___step(" then
    throwError "unwrapped an escaping result"
