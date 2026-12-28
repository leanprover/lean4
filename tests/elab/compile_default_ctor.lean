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

public def missing (x : Many) : Bool :=
  match x with
  | .missing => true
  | _ => false

public inductive Mixed where
  | zero
  | one (n : Nat)
  | two
  | three (a b : Nat)

public def isTwo (x : Mixed) : Bool :=
  match x with
  | .two => true
  | _ => false

public def nameHash (n : Name) := n.hash

run_meta do
  for (fn, i) in [(``missing, 2), (``isTwo, 2), (``nameHash, 0)] do
    let c ← emitCForDecls (← getMainModule) #[fn]
    unless c.contains s!" == lean_box({i})" && !c.contains "lean_obj_tag(" do
      throwError "expected a direct comparison with the scalar constructor in {fn}"
