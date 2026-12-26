module
meta import Lean.Compiler.LCNF.EmitC

/-! Check that projecting a field from a reference can skip ownership of the intermediate value. -/

open Lean Compiler LCNF

set_option compiler.postponeCompile false

public def both {σ} (r : ST.Ref σ (Nat × Nat)) : ST σ Nat := do
  let p ← r.get
  return p.1 + p.2

run_meta do
  let c ← emitC (← getMainModule)
  if c.contains " = lean_st_ref_get_proj(" then throwError "the parent has multiple uses"
  unless c.contains " = lean_st_ref_get(" do throwError "expected a normal read"

public def second {σ} (r : ST.Ref σ (Nat × Array Nat)) : ST σ (Array Nat) := do
  return (← r.get).2

run_meta do
  let c ← emitC (← getMainModule)
  unless c.contains " = lean_st_ref_get_proj(" do throwError "expected a projected read"

public def nested {σ} (r : ST.Ref σ ((Array Nat × Nat) × Nat)) : ST σ Nat := do
  return (← r.get).1.2

run_meta do
  let c ← emitC (← getMainModule)
  unless c.contains " = lean_st_ref_get_proj2(" do throwError "expected a nested projected read"
