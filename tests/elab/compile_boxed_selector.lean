module
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil

/-! A boxed selector already owns the reference it returns. Keep ordinary bodies and externs intact. -/

set_option compiler.postponeCompile false

@[noinline] public def keep (xs : @& Array Nat) := xs
@[noinline] public def keepNat (n : @& Nat) := n
@[extern "lean_boxed_external"] public def overrideId (n : @& Nat) := n
@[noinline] public def change (n : @& Nat) := n+1

open Lean Compiler LCNF

run_meta do
  let emit := fun n => do
    let (decls, _) ← collectUsedDecls #[mkBoxedName n]
    emitCForDecls (← getMainModule) (decls.map (·.name))
  for (n, call) in [(``keep, " = l_keep("), (``keepNat, " = l_keepNat(")] do
    let c ← emit n
    unless c.contains "___boxed(" do throwError "expected a boxed selector"
    if c.contains call then throwError "retained a call in boxed selector {n}"
  unless (← emit ``change).contains " = l_change(" do throwError "dropped a nontrivial call"
  unless (← emit ``overrideId).contains " = lean_boxed_external(" do throwError "dropped an extern call"
