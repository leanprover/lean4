module
meta import Lean.Compiler.LCNF.EmitC

/-! Check generated calls for escaping reference contents and in-place reference updates. -/

set_option compiler.postponeCompile false

public def snapshot (r : IO.Ref (Array Nat)) : BaseIO (Array Nat) := r.get

public def update (r : IO.Ref (Array Nat)) (n : Nat) : BaseIO Unit := do
  r.modify (·.push n)

open Lean Compiler LCNF

run_meta do
  let c ← emitCForDecls (← getMainModule) #[``snapshot, ``update]
  for op in ["get", "take", "put"] do
    unless c.contains s!"lean_st_ref_{op}_inline(" do
      throwError "expected inline reference operation {op}"
