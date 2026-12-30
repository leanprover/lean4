module
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil

/-! Test static lookup for boxed bytes returned inside one-field objects. -/

-- Keep IO results boxed so the C emitter sees the final constructor.
set_option compiler.unboxResults false

open Lean Compiler LCNF
set_option compiler.postponeCompile false

public def byteResult (r : IO.Ref Nat) (n : UInt8) : IO UInt8 := do
  r.set n.toNat
  return n + 1

public def flagResult (r : IO.Ref Nat) (n : Nat) : IO Bool := do
  return (← r.get) < n

public def wordResult (r : IO.Ref Nat) (n : UInt16) : IO UInt16 := do
  r.set n.toNat
  return n + 1

public def someByte (n : UInt8) : Option UInt8 := some (n + 1)

run_meta do
  for decl in [``byteResult, ``flagResult, ``wordResult, ``someByte] do
    let (decls, _) ← collectUsedDecls #[decl]
    let c ← emitCForDecls (← getMainModule) (decls.map (·.name))
    let expected := decl == ``byteResult || decl == ``flagResult
    unless c.contains "lean_ctor_0_uint8(" == expected do
      throwError "unexpected byte result code for {decl}"
