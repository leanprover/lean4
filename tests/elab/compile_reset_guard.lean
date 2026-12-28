module
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil

/-! Transfer an array field on the exclusive path when a bounds guard separates projection and reset. -/

set_option compiler.postponeCompile false

public inductive Node where
  | entries (es : Array Nat)
  | collision (ks vs : Array Nat)

@[noinline] public def replace (x : Node) (h : USize) (v : Nat) : Node :=
  match x with
  | .entries es =>
    let j := (h &&& 31).toNat
    .entries (es.modify j fun a => a + v)
  | .collision .. => x

open Lean Compiler LCNF

run_meta do
  let (decls, _) ← collectUsedDecls #[``replace]
  let c ← emitCForDecls (← getMainModule) (decls.map (·.name))
  unless c.contains "lean_is_exclusive(" && c.contains "lean_array_fget_borrowed(" do
    throwError "expected a reset and array exchange"
  if c.contains "lean_dec(v_unused_" then
    throwError "dropped the array field instead of transferring it"
  unless c.contains "lean_inc_ref(v_es_" do
    throwError "missing increment for the shared case"
  unless c.contains "lean_dec_ref(v_x_" do
    throwError "tested a reset target for a scalar"
