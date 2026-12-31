module
meta import Lean.Compiler.LCNF.EmitC

/-! Test lowering of a comparison with a successor to a strict comparison. -/

set_option compiler.postponeCompile false

section
set_option compiler.checkTypes true

public def leSucc (x y : Nat) : Bool := decide (x + 1 ≤ y)
public def leSucc' (x y : Nat) : Bool := decide (x.succ ≤ y)
public def rawLt (p q : String.Pos.Raw) : Bool := decide (p < q)
public def guarded (x y : Nat) : Nat := if x + 1 ≤ y then y else x
public def leTwo (x y : Nat) : Bool := decide (x + 2 ≤ y)
public def ordinary (x y : Nat) : Bool := decide (x ≤ y)
public def both (x y : Nat) : Nat := if x + 1 ≤ y then x + 1 else y
public def boolean (x y : Nat) : Bool := Nat.ble (x + 1) y

end

open Lean Compiler LCNF

run_meta do
  let emit := fun n => do emitCForDecls (← getMainModule) #[n]
  for n in [``leSucc, ``leSucc', ``rawLt, ``guarded, ``boolean] do
    let c ← emit n
    unless c.contains " = lean_nat_dec_lt(" && !c.contains " = lean_nat_add(" do
      throwError "expected a strict comparison without a successor in {n}"
  for n in [``leTwo, ``ordinary] do
    unless (← emit n).contains " = lean_nat_dec_le(" do
      throwError "expected a non-strict comparison in {n}"
  unless (← emit ``both).contains " = lean_nat_add(" do
    throwError "discarded a live addition"
