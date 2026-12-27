module
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil

/-! Inspect local workers that return a payload directly after a successful IO operation. -/

set_option compiler.postponeCompile false

@[noinline] public def nextNumber (r : IO.Ref Nat) : IO Nat := do
  let n ← r.get
  r.set (n+1)
  return n

public def larger (r : IO.Ref Nat) : IO Bool := do
  return (← nextNumber r) > 7

@[noinline] public def mayFail (r : IO.Ref Nat) : IO Nat := do
  let n ← r.get
  if n == 0 then throw <| IO.userError "missing"
  return n+1

public def fallback (r : IO.Ref Nat) : IO Nat := do
  return (← mayFail r) + 7

public def keepResult (r : IO.Ref Nat) := nextNumber r

open Lean Compiler LCNF

run_meta do
  let emit := fun n => do
    let (decls, _) ← collectUsedDecls #[n]
    emitCForDecls (← getMainModule) (decls.map (·.name))
  let c ← emit ``larger
  unless c.contains " = l_nextNumber___success(" do
    throwError "expected a direct payload from nextNumber"
  for n in [``fallback, ``keepResult] do
    if (← emit n).contains "___success(" then
      throwError "unexpected worker for a failing or escaping result"
