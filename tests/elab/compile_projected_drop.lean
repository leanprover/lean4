module
meta import Lean.Compiler.LCNF.PhaseExt

/-! Check ownership transfer in the final impure LCNF. -/

open Lean Compiler LCNF
set_option compiler.postponeCompile false

public inductive Payload where
  | small (v : Array Nat)
  | large (v : Array Nat) (xs : List Nat) (n : UInt64)
  | pair (v w : Array Nat)
  | sparse (v : Array Nat) (xs ys : List Nat)

@[noinline] public def payloadValue : Payload → Array Nat
  | .small v => v.push 1
  | .large v _ _ => v.push 2
  | .pair v w => v ++ w
  | .sparse v _ _ => v.push 3

@[noinline] public def takePair (x : Array Nat × Array Nat) := x.2.push 2
@[noinline] public def borrowPair (x : @& (Array Nat × Array Nat)) := x.2.push 2

meta def checkTransfers (name : Name) (expected : Nat × Nat × Nat) : CoreM Unit := do
  let some decl ← getLocalImpureDecl? name | throwError "missing {name}"
  let .code code := decl.value | throwError "expected code for {name}"
  let counts ← IO.mkRef (0, 0, 0)
  code.forM fun c => do
    match c with
    | .let { value := .isShared .., .. } _ => counts.modify fun (s, d, o) => (s+1, d, o)
    | .del .. => counts.modify fun (s, d, o) => (s, d+1, o)
    | .oset _ _ .erased _ => counts.modify fun (s, d, o) => (s, d, o+1)
    | _ => pure ()
  unless (← counts.get) == expected do
    throwError "unexpected sharing checks, deletes and cleared fields in {name}: {repr (← counts.get)}"

-- Only the sparse case clears a slot and delegates the other fields to the destructor.
run_meta checkTransfers ``payloadValue (4, 3, 1)
-- The product's layout is unknown here. Its other field still needs to be released.
run_meta checkTransfers ``takePair (1, 0, 1)
run_meta checkTransfers ``borrowPair (0, 0, 0)
