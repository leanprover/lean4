module
import Lean.Kernel.Nbe.Soundness
meta import Lean.Meta.Basic
meta import Lean.Kernel.Nbe.Spec
meta import Lean.Kernel.Nbe

/-!
Compare direct substitution with both sharing evaluators. A definite result can
require different fuel in each interpreter, especially with repeated arguments.
-/

open Lean Lean.Kernel.Nbe

example (env : Kernel.Environment) (e : Expr) (n bytes slots : Nat) (r : LBool)
    (h : evalBool env e n bytes slots = r) (hr : r ≠ .undef) :
    ∃ fuel, Spec.evalBool env e fuel bytes = r :=
  evalBool_sound h hr

example (env : Kernel.Environment) (e : Expr) (n bytes slots : Nat) (r : LBool)
    (h : Machine.evalBool env e n bytes slots = r) (hr : r ≠ .undef) :
    ∃ fuel, Spec.evalBool env e fuel bytes = r :=
  Machine.evalBool_sound h hr

def twice :=
  let x := Nat.add (nat_lit 20) (nat_lit 1)
  Nat.beq (Nat.add x x) (nat_lit 42)
def dependentLet := let α := Bool; @id α true
def appliedLet := (let f := fun x : Bool => x; f) false
def nested := (fun x : Nat => let f := fun y : Nat => x - y; (fun x => f x) 2) 7 == 5
def applied := ((fun x : Nat => fun y : Nat => x + y), false).1 2 3 == 6
def recursive := ([2, 3, 5].map (· * 2)).sum == 20
def bytes := b"\x00\xFF".data.toList == [0, 255]
def lifted := Quot.lift (fun x : Nat => x == 3)
  (by intro a b h; cases h; rfl) (Quot.mk (@Eq Nat) 2)
opaque hidden : Bool := true
def lazyTest := if true then nested else hidden

run_meta do
  let env := (← getEnv).toKernelEnv
  let e := mkLet `x (mkConst ``Bool) (mkConst ``Bool.true) (mkBVar 0)
  unless Spec.evalBool env e 1 == .undef && Spec.evalBool env e 2 == .true do
    throwError "expected one ζ-step followed by the constructor"
  for (c, expected) in [(``twice, LBool.true), (``nested, .true), (``applied, .false),
      (``dependentLet, .true), (``appliedLet, .false),
      (``recursive, .true), (``bytes, .true), (``lifted, .false), (``hidden, .undef),
      (``lazyTest, .true)] do
    let e := mkConst c
    for n in [0, 1000, 2000] do
      let r := Spec.evalBool env e n
      unless r == (if n == 0 then .undef else expected) do
        throwError "unexpected substitution result {r} for {c} at fuel {n}"
    for slots in [0, 1, 7, 8192] do
      unless evalBool env e (cacheSize := slots) == expected &&
          Machine.evalBool env e (cacheSize := slots) == expected do
        throwError "unexpected sharing result for {c} with {slots} slots"
