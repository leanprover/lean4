module
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil

/-! Test static one-field results after effects and dynamic payloads that still require allocation. -/

-- Keep IO results boxed so the C emitter sees the final constructor.
set_option compiler.unboxResults false

open Lean Compiler LCNF
set_option compiler.postponeCompile false

public def unitResult (r : IO.Ref Nat) : IO Unit := r.set 1

public def emptyResult (r : IO.Ref Nat) : IO (Option Nat) := do
  r.set 2
  return none

public def falseResult (r : IO.Ref Nat) : IO Bool := do
  r.set 3
  return false

public def dynamicResult (r : IO.Ref Nat) : IO Nat := r.get

public def wideResult (r : IO.Ref Nat) : IO Nat := do
  r.set 4
  return 2^100

run_meta do
  let emit := fun n => do
    let (decls, _) ← collectUsedDecls #[n]
    emitCForDecls (← getMainModule) (decls.map (·.name))
  for decl in [``unitResult, ``emptyResult, ``falseResult] do
    let c ← emit decl
    unless c.contains "static const lean_ctor_object" && !c.contains "lean_alloc_ctor" do
      throwError "expected static result in {decl}"
  for decl in [``dynamicResult, ``wideResult] do
    let c ← emit decl
    if c.contains "static const lean_ctor_object" then
      throwError "unexpected static result in {decl}"
