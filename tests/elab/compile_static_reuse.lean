module
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil

/-! Check that static results of IO binds remain available after reuse insertion. -/

-- Keep IO results boxed so the C emitter sees the final constructor.
set_option compiler.unboxResults false

open Lean Compiler LCNF
set_option compiler.postponeCompile false

@[noinline] public def readNonzero (n : Nat) : IO Nat := do
  if n == 0 then throw <| IO.userError "zero"
  return n + 1

public def testSmall (n : Nat) : IO Bool := do
  return (← readNonzero n) < 17

public def ignoreValue (n : Nat) : IO Unit := do
  discard <| readNonzero n

public def transformValue (n : Nat) : IO Nat := do
  return (← readNonzero n) + 7

run_meta do
  for (decl, expect) in [(``testSmall, "lean_ctor_0_uint8("),
      (``ignoreValue, "static const lean_ctor_object _result"),
      (``transformValue, "lean_ctor_set(")] do
    let (decls, _) ← collectUsedDecls #[decl]
    let c ← emitCForDecls (← getMainModule) (decls.map (·.name))
    unless c.contains expect do throwError "missing {expect} for {decl}"
