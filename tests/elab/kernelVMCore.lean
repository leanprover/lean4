module
import Lean
meta import Lean.Kernel.VM.Core

/-! Compile closed Boolean computations. Exercise both answers, rejected inputs and fuel exhaustion. -/

namespace Lean.Kernel.VM.CoreTests
open Lean Meta Elab Command

example {env : Kernel.Environment} {e : Expr} {fuel : Nat}
    (defined : Core.evaluate env e fuel ≠ .undef) :
    ∃ n, Spec.evalBool (.kernel env) e n = Core.evaluate env e fuel :=
  Core.evaluate_sound defined

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let check := fun (e : Expr) (expected : LBool) => do
    unless Core.evaluate env e == expected do throwError "wrong result for {e}"
    unless Core.evaluate env e 0 == .undef do throwError "ignored execution fuel"
  check (mkConst ``Bool.true) .true
  check (mkConst ``Bool.false) .false
  check (mkBVar 0) .undef
  check (mkRawNatLit 0) .undef
  check (mkApp2 (mkConst ``Nat.beq) (mkConst ``Bool.true) (mkRawNatLit 1)) .undef
  check (mkApp (mkConst ``Nat.succ) (mkRawNatLit 2)) .undef
  check (mkApp2 (mkConst ``Nat.ble) (mkBVar 0) (mkRawNatLit 1)) .undef
  for (prop,expected) in #[
      (← `(0 = 0),LBool.true), (← `(3 = 4),.false),
      (← `(3 < 4),.true), (← `(4 ≤ 3),.false),
      (← `(Nat.add 3 4 = 7),.true), (← `(Nat.gcd 25 10 = 2),.false),
      (← `(Nat.mul (Nat.succ 3) 2 = Nat.pow 2 3),.true),
      (← `(Nat.mod (Nat.div 19 3) 4 = 2),.true),
      (← `(Nat.sub 3 4 = 0),.true),
      (← `(Nat.land 13 6 = 4),.true), (← `(Nat.lor 13 6 = 15),.true),
      (← `(Nat.xor 13 6 = 11),.true),
      (← `(Nat.shiftLeft 5 3 = Nat.shiftRight 80 1),.true),
      (← `((let a := 100; let b := Nat.mul a a; Nat.add b a) = 10100),.true),
      (← `((let a := 8; let b := Nat.add 13 a; Nat.sub a b) = 13),.false)] do
    let type ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    check (← instantiateMVars (← mkDecide (← instantiateMVars type))) expected

/-- info: 'Lean.Kernel.VM.Core.Session.eval_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lean.Kernel.VM.Core.Session.eval_sound
/-- info: 'Lean.Kernel.VM.Core.evaluate_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lean.Kernel.VM.Core.evaluate_sound
end Lean.Kernel.VM.CoreTests

namespace Lean.Kernel.VM.CoreTests
open Lean Meta Elab Command

def square (x : Nat) := Nat.mul x x
def update (x k : Nat) := Nat.add (square x) k
def preset : Nat := update 3 2
opaque hidden : Nat := 8

run_cmd liftTermElabM do
  for (prop,expected) in #[
      (← `(square 11 = 121),LBool.true),
      (← `(square 11 = 11),.false),
      (← `(update 7 11 = 60),.true),
      (← `(preset = 11),.true),
      (← `((let n := 8; update n n) = 72),.true),
      (← `(hidden = 8),.undef)] do
    let type ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars type))
    unless Core.evaluate (← getEnv).toKernelEnv e == expected do throwError "wrong result at {e}"
end Lean.Kernel.VM.CoreTests

namespace Lean.Kernel.VM.CoreTests
open Lean Meta Elab Command

def ignoreArg (_ : Nat) (k : Nat) := k

run_cmd liftTermElabM do
  for prop in [← `(ignoreArg hidden 3 = 3), ← `((let _x := hidden; 3) = 3)] do
    let type ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars type))
    unless Core.evaluate (← getEnv).toKernelEnv e == .true do throwError "forced unused argument at {e}"
end Lean.Kernel.VM.CoreTests

namespace Lean.Kernel.VM.CoreTests
open Lean Meta Elab Command

def isZero (n : Nat) : Bool := Nat.beq n 0
def flipped (x : Bool) : Bool := !x

run_cmd liftTermElabM do
  for (prop,expected) in #[
      (← `(false = true),LBool.false), (← `(false = false),.true),
      (← `(flipped true = false),.true),
      (← `(isZero 0 = true),.true), (← `(isZero 1 = true),.false),
      (← `(Bool.beq (isZero 4) (isZero 5) = true),.true)] do
    let type ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars type))
    unless Core.evaluate (← getEnv).toKernelEnv e == expected do throwError "wrong result at {e}"
end Lean.Kernel.VM.CoreTests

namespace Lean.Kernel.VM.CoreTests
open Lean Meta Elab Command

structure Point where
  x : Nat
  y : Nat

def point (x : Nat) : Point := ⟨x, Nat.succ x⟩
def first (p : Nat × Nat) := p.1
def value (p : Point × Bool) := p.1.y

run_cmd liftTermElabM do
  for (prop,expected) in #[
      (← `((point 4).y = 5), LBool.true),
      (← `((point 4).x = 5), .false),
      (← `(first (3,4) = 3), .true),
      (← `(value (point 7,true) = 3), .false),
      (← `(value (point 7,false) = 8), .true)] do
    let type ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars type))
    unless Core.evaluate (← getEnv).toKernelEnv e == expected do throwError "wrong result at {e}"
  let env := (← getEnv).toKernelEnv
  let cell := mkApp2 (mkConst ``Point.mk) (mkRawNatLit 5) (mkRawNatLit 10)
  for bad in [Expr.proj ``Prod 0 cell, Expr.proj ``Point 2 cell] do
    let eq := mkApp2 (mkConst ``Nat.beq) bad (mkRawNatLit 5)
    unless Core.evaluate env eq == .undef do throwError "accepted a bad projection"
end Lean.Kernel.VM.CoreTests

namespace Lean.Kernel.VM.CoreTests
open Lean Meta Elab Command

def alias := update
def other := alias

run_cmd liftTermElabM do
  for (prop,expected) in #[
      (← `(other 7 11 = 60), LBool.true),
      (← `(3 ≠ 5),.true), (← `(3 ≠ 3),.false),
      (← `(¬ 1 < 4),.false), (← `(¬ 3 ≤ 2),.true),
      (← `(True),.true), (← `(False),.false)] do
    let type ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars type))
    unless Core.evaluate (← getEnv).toKernelEnv e == expected do throwError "wrong result at {e}"
end Lean.Kernel.VM.CoreTests

namespace Lean.Kernel.VM.CoreTests
open Lean Meta Elab Command

run_cmd liftTermElabM do
  for (prop, expected) in #[
      (← `((true && false) = true), LBool.false),
      (← `((true && true) = true), .true),
      (← `((false && true) = false), .true),
      (← `((true || false) = true), .true),
      (← `((false || false) = true), .false),
      (← `((false || true) = true), .true)] do
    let type ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars type))
    unless Core.evaluate (← getEnv).toKernelEnv e == expected do throwError "wrong result at {e}"
end Lean.Kernel.VM.CoreTests

namespace Lean.Kernel.VM.CoreTests
open Lean Meta Elab Command

def select (a b : Nat) : Nat := if a < b then a else b

run_cmd liftTermElabM do
  for (prop, expected) in #[
      (← `(select 4 2 = 2), LBool.true),
      (← `(select 2 4 = 4), .false),
      (← `((if true then 3 else 4) = 3), .true),
      (← `((if h : 3 < 4 then 3 else 4) = 4), .false),
      (← `((if h : 4 < 3 then 3 else 4) = 4), .true),
      (← `(cond true true false = true), .true),
      (← `(cond false true false = true), .false),
      (← `(Bool.rec (motive := fun _ => Nat) 2 4 false = 2), .true),
      (← `(Bool.rec (motive := fun _ => Nat) 2 4 true = 2), .false)] do
    let type ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars type))
    unless Core.evaluate (← getEnv).toKernelEnv e == expected do throwError "wrong result at {e}"
end Lean.Kernel.VM.CoreTests
