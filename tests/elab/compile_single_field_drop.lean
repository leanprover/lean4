module
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil

/-! Check ownership transfer on the final projection from a single-field constructor. -/

set_option compiler.postponeCompile false

@[noinline] public def choose (b : Bool) (a : Nat) : Except String Nat :=
  if b then .ok a else .error "missing"

public def extract (b : Bool) (a : Nat) : Nat :=
  match choose b a with
  | .ok v => v
  | .error _ => 0

public def retain (b : Bool) (a : Nat) : Except String Nat × Nat :=
  let r := choose b a
  match r with
  | .ok v => (r, v)
  | .error _ => (r, 0)

open Lean Compiler LCNF

run_meta do
  let emit := fun n => do
    let (decls, _) ← collectUsedDecls #[n]
    emitCForDecls (← getMainModule) (decls.map (·.name))
  let c ← emit ``extract
  unless c.contains "lean_free_ctor(" && c.contains "lean_inc(" do
    throwError "expected ownership transfer and a shared fallback"
  if (← emit ``retain).contains "lean_free_ctor(" then
    throwError "cannot transfer from a live parent"
