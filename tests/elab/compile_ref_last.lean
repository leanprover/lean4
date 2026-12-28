module
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil

/-! Transfer a snapshot out of a dead local reference and retain the shared fallback. -/

set_option compiler.postponeCompile false

@[noinline] public def keep (r : IO.Ref (Array Nat)) := r

public def finish (r : IO.Ref (Array Nat)) : BaseIO (Array Nat) := do
  (keep r).get

public def retain (r : IO.Ref (Array Nat)) : BaseIO (Array Nat × IO.Ref (Array Nat)) := do
  let r := keep r
  return (← r.get, r)

open Lean Compiler LCNF

run_meta do
  let emit := fun n => do
    let (decls, _) ← collectUsedDecls #[n]
    emitCForDecls (← getMainModule) (decls.map (·.name))
  let c ← emit ``finish
  unless c.contains "lean_is_exclusive(" && c.contains "lean_st_ref_get_borrowed(" &&
      c.contains "lean_free_small_object(" && c.contains "lean_st_ref_get_inline(" do
    throwError "expected a consuming reference read"
  if (← emit ``retain).contains "lean_free_small_object(" then
    throwError "reference is still live"
