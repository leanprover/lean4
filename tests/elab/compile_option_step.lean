module
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil

/-! A local IO call followed by two matches can return the payload of an option directly. -/

set_option compiler.postponeCompile false

@[noinline] public def request (n : Nat) : IO (Option Nat) := do
  if n == 0 then throw (IO.userError "zero")
  if n == 1 then return none
  return some (n+1)

public def extractRequest (n : Nat) : IO Bool := do
  let some m ← request n | return false
  return m > 4

public def returnRequest (n : Nat) := request n

public def pairRequest (n : Nat) : IO (Nat × Option Nat) := do
  let o ← request n
  return (n, o)

open Lean Compiler LCNF

run_meta do
  let emit := fun n => do
    let (decls, _) ← collectUsedDecls #[n]
    emitCForDecls (← getMainModule) (decls.map (·.name))
  unless (← emit ``extractRequest).contains " = l_request___optstep(" do
    throwError "missing direct option worker"
  for n in [``returnRequest, ``pairRequest] do
    if (← emit n).contains " = l_request___optstep(" then
      throwError "option escapes in {n}"
