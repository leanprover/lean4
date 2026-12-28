module
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil

/-! Borrow a field selected in a conditional while its owner remains live in the join. -/

set_option compiler.postponeCompile false

public structure Rows where
  left : Array Nat
  right : Array Nat

@[noinline] public def supply (n : Nat) : Rows := ⟨#[n, n+1], #[n+2]⟩
@[noinline] public def sizeOfRow (xs : @& Array Nat) := xs.size

public def keepRows (n : Nat) (b : Bool) :=
  let rows := supply n
  let row := if b then rows.left else rows.right
  (sizeOfRow row, rows)

public def takeRow (n : Nat) (b : Bool) :=
  let rows := supply n
  let row := if b then rows.left else rows.right
  (sizeOfRow row, row)

public def mixedRows (n : Nat) (b : Bool) :=
  let rows := supply n
  let row := if b then rows.left else #[n]
  (sizeOfRow row, rows)

open Lean Compiler LCNF
run_meta do
  let emit := fun n => do
    let (decls, _) ← collectUsedDecls #[n]
    emitCForDecls (← getMainModule) (decls.map (·.name))
  let c ← emit ``keepRows
  if c.contains "lean_inc_ref(v_left" || c.contains "lean_inc_ref(v_right" then
    throwError "unnecessary retain in the branch"
  for name in [``takeRow, ``mixedRows] do
    unless (← emit name).contains "lean_inc_ref(v_left" do
      throwError "lost ownership of row in {name}"
