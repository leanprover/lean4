module
public import Lean.CoreM
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil

/-! Check that a system check followed by a successful return has no intermediate IO result. -/

open Lean Compiler LCNF
set_option compiler.postponeCompile false

public def budgetCheck (val : Nat) : CoreM Nat := do
  Core.checkSystem "budgetCheck"
  return val

run_meta do
  let (decls, _) ← collectUsedDecls #[``budgetCheck]
  let c ← emitCForDecls (← getMainModule) (decls.map (·.name))
  unless c.contains "lean_get_and_increment_heartbeats(" && !c.contains "l_Lean_Core_checkSystem(" do
    throwError "expected inline budget check"
