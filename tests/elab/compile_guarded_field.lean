module
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil

/-! Delay acquiring an array field until a branch needs to retain it after a size test. -/

set_option compiler.postponeCompile false

public structure Bag where
  n : Nat
  values : Array Nat

public def growAt (b : Bag) (i : Nat) : Array Nat :=
  let xs := b.values
  if i < xs.size then xs.push 7 else #[]

public def growIf (b : Bag) : Array Nat :=
  let xs := b.values
  if 0 < xs.size then xs.push 7 else #[]

open Lean Compiler LCNF
run_meta do
  for n in [``growAt, ``growIf] do
    let (decls, _) ← collectUsedDecls #[n]
    let c ← emitCForDecls (← getMainModule) (decls.map (·.name))
    let parts := c.splitOn " = lean_array_get_size("
    unless parts.length == 2 && !parts.head!.contains "lean_inc_ref(v_values" &&
        (parts[1]!).contains "lean_inc_ref(v_values" do
      throwError "expected an increment only after the size check in {n}"
