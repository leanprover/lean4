module
meta import Lean.Compiler.LCNF.EmitC

/-! Recover a unique constructor hidden by a wildcard before RC insertion.
With two possible object constructors a pointer test is insufficient. -/

set_option compiler.postponeCompile false

public def unpack (x : Option Nat) : Nat :=
  if let some n := x then n else 7

public def absent (x : Option Nat) : Bool :=
  match x with
  | none => true
  | _ => false

public inductive Result where
  | value (n : Nat)
  | missing

public def readResult (x : Result) : Nat :=
  match x with
  | .value n => n
  | _ => 0

public inductive Many where
  | one (n : Nat)
  | two (n : Nat)
  | missing

public def readOne (x : Many) : Nat :=
  match x with
  | .one n => n
  | _ => 0

open Lean Compiler LCNF
run_meta do
  for fn in [``unpack, ``absent, ``readResult] do
    let c ← emitCForDecls (← getMainModule) #[fn]
    unless c.contains "lean_is_scalar(" && !c.contains "lean_obj_tag(" do
      throwError "expected a scalar test in {fn}"
  let c ← emitCForDecls (← getMainModule) #[``readOne]
  unless c.contains "lean_obj_tag(" do
    throwError "cannot conflate two object constructors"
