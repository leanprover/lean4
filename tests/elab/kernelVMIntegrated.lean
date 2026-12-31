module

meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Spec

/-! Check integer and array operations in elaborated decisions. -/

namespace Lean.Kernel.VM.Core
open Lean Elab Command Meta

run_cmd liftTermElabM do
  for (prop, expected) in [
      (← `((2 : Int) = 2), LBool.true),
      (← `((3 : Int) = 2), .false),
      (← `(Int.neg 4 < 0), .true),
      (← `(Int.negOfNat 4 ≤ Int.negSucc 5), .false),
      (← `(Int.subNatNat 3 8 = Int.neg 5), .true),
      (← `(Int.add (Int.negSucc 1) 3 = 1), .true),
      (← `(Int.sub 3 8 = Int.neg 5), .true),
      (← `(Int.mul (Int.neg 3) (Int.neg 2) = 5), .false),
      (← `(Int.ediv (Int.neg 7) 3 = Int.neg 3), .true),
      (← `(Int.tdiv (Int.neg 7) 3 = Int.neg 2), .true),
      (← `(Int.emod (Int.neg 7) 3 = 2), .true),
      (← `(Int.tmod (Int.neg 7) 3 = Int.neg 1), .true),
      (← `(Int.pow (Int.neg 2) 3 = Int.neg 8), .true),
      (← `(Int.natAbs (Int.ofNat 3) = 3), .true),
      (← `(Int.toNat (Int.neg 9) = 0), .true),
      (← `((Array.replicate 4 (3 : Int)).getD 2 0 = 3), .true),
      (← `((Array.replicate 4 (3 : Int)).getD 5 0 = 3), .false),
      (← `((let a := Array.replicate 4 (3 : Int); a.set! 1 (Int.neg 2) |>.getD 1 0) = Int.neg 2), .true),
      (← `(Array.getInternal (Array.replicate 3 5) 1 (by decide) = 5), .true),
      (← `(((Array.replicate 3 5).set 1 4 (by decide))[1] = 4), .true),
      (← `((Array.replicate 2 (Array.replicate 3 true))[0][1] = true), .true),
      (← `(((Array.replicate 3 5).push 6).pop.size = 3), .true),
      (← `(((Array.replicate 3 5).toList.toArray).size = 2), .false)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    let env := (← getEnv).toKernelEnv
    let some p := compile env e 512 | throwError "could not compile {e}"
    if p.val.decls.any (fun d => d.name == ``OfNat.ofNat || d.name == ``instOfNat) then
      throwError "compiled numeral wrappers for {e}"
    let actual := evaluate env e
    unless actual == expected do
      logError "unexpected result {actual} for {e}, expected {expected}"

namespace ArrayWrites

inductive Item where
  | empty
  | full (n : Nat)

def read : Item → Nat
  | .empty => 0
  | .full n => n

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (prop, expected) in [
      (← `((((Array.empty : Array (Option Nat)).push (some 6))[0]'(by decide)).getD 0 = 6), LBool.true),
      (← `(read (((Array.replicate 1 Item.empty).push (.full 7))[0]'(by decide)) = 0), .true),
      (← `(read (((Array.replicate 1 Item.empty).push (.full 7))[1]'(by decide)) = 7), .true),
      (← `(read (((Array.replicate 2 Item.empty).set 1 (.full 8) (by decide))[1]'(by decide)) = 8), .true),
      (← `(read (((Array.replicate 2 (Item.full 9)).set! 0 .empty)[0]'(by decide)) = 9), .false),
      (← `(read (((Array.replicate 2 (Item.full 9)).set! 0 .empty)[1]'(by decide)) = 9), .true),
      (← `(read (((Array.replicate 1 Item.empty).setIfInBounds 0 (.full 4))[0]'(by decide)) = 4), .true),
      (← `(read (((Array.replicate 1 Item.empty).setIfInBounds 1 (.full 4))[0]'(by decide)) = 4), .false)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    unless Kernel.VM.Spec.evalBool (.kernel env) e 30000 == expected do
      logError m!"unexpected reference result for {e}"
    let actual := evaluate env e
    unless actual == expected do
      logError m!"unexpected result {actual} for {e}, expected {expected}"

end ArrayWrites

end Lean.Kernel.VM.Core
