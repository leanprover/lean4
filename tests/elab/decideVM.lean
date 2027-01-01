module
import Lean
meta import all Lean.Elab.Tactic.Decide
meta import Lean.Kernel.VM.Core
import all Init.Data.UInt.Decidable

/-!
Test the elaborator's VM path for ordinary `decide`, including transparency,
local instances, proof hints, and fallback to elaborator reduction.
-/

open Lean Meta

def twice (n : Nat) := n + n
theorem plain : twice 7 = 14 := by decide
theorem plainNoVM : twice 7 = 14 := by decide -vm
theorem reverted (x : Nat) (h : x < 5) : x + 1 ≤ 5 := by decide +revert
theorem zeta : True := by
  let n := 7
  have : twice n = 14 := by decide
  trivial

@[irreducible] def hidden : Nat := 7
def nested := twice hidden

example : nested = 14 := by
  fail_if_success decide
  decide +kernel

example : nested = 14 := by
  fail_if_success decide -vm
  decide -vm +kernel

-- Inferring a callback's argument layout may require inspecting an irreducible
-- type synonym. The computation itself must respect transparency.
def Alias := Nat
def pack (n : Nat) : Alias := n
def unpack (n : Alias) : Nat := n
attribute [irreducible] Alias

def throughAlias (n : Nat) := (fun f : Alias → Nat => f (pack n)) unpack

@[irreducible] def IrredPos (n : Nat) : Prop := n > 0
structure IrredBox where
  val : Nat
  prf : IrredPos val
def checkIrredSub (x : { n : Nat // IrredPos n }) : Bool := x.1 == 7
def checkIrredBox (x : IrredBox) : Bool := x.val == 7
def withIrredProof (h : IrredPos 7) : Bool := checkIrredSub ⟨7, h⟩ && checkIrredBox ⟨7, h⟩

theorem irredPos7 : IrredPos 7 := by unfold IrredPos; decide

run_meta do
  for (x, expected) in [(mkRawNatLit 7, LBool.true), (mkRawNatLit 8, .false), (mkConst ``hidden, .undef)] do
    let e ← mkDecide (← mkEq (mkApp (mkConst ``throughAlias) x) (mkRawNatLit 7))
    unless (← Elab.Tactic.decideVM e) == expected do
      throwError "unexpected VM answer for {e}, expected {expected}"
  let irredExpr ← mkDecide (← mkEq (mkApp (mkConst ``withIrredProof) (mkConst ``irredPos7)) (mkConst ``Bool.true))
  unless (← Elab.Tactic.decideVM irredExpr) == .true do
    throwError "expected VM to erase irreducible Prop alias in {irredExpr}"

-- Check the same proposition in both modes within one auxiliary lemma cache.
theorem mixed : twice 8 = 16 ∧ twice 8 = 16 ∧ twice 8 = 16 := by
  constructor
  · decide +kernel
  constructor
  · decide -vm +kernel
  · decide +kernel

run_meta do
  let env ← getEnv
  let proof := fun n => do
    let some (.thmInfo thm) := env.find? n | throwError "expected theorem {n}"
    pure thm.value
  let p ← proof ``plainNoVM
  unless p.isAppOfArity ``of_decide_eq_true 3 && p.appArg! == reflBoolTrue do
    throwError "unexpected reduction hint for decide -vm"
  let p ← proof ``mixed
  let first := p.appFn!.appArg!
  let second := p.appArg!.appFn!.appArg!
  let third := p.appArg!.appArg!
  unless first == third && (← proof first.constName!).appArg!.isAppOfArity ``vmReduce 2 &&
      (← proof second.constName!).appArg! == reflBoolTrue do
    throwError "decide +kernel reused a proof from the wrong reduction mode"

-- Preprocessing closes the goal, but instance synthesis can introduce a free variable.
theorem localInst : 1 = 1 := by
  letI : Decidable (1 = 1) := isTrue rfl
  decide

def smallFin : Fin 5 :=
  let rec bound : 0 < 5 := by decide
  ⟨0, bound⟩

attribute [local instance] UInt64.instDecidableForall

-- Ordinary whnf needs a larger recursion stack for this counterexample.
abbrev midpointClaim := ∀ lo hi : UInt64, lo ≤ hi → lo ≤ (lo + hi) / 2 ∧ (lo + hi) / 2 ≤ hi

set_option maxRecDepth 8192 in
theorem midpoint : ¬ midpointClaim := by decide

/--
error: maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
-/
#guard_msgs in
example : ¬ midpointClaim := by decide -vm

run_cmd do
  if (← IO.getEnv "LEAN_KERNEL_VM").getD "on" == "on" then
    Elab.Command.elabCommand (← `(example : ¬ midpointClaim := by decide))

-- Ordinary conversion can compare an opaque term to itself without evaluating it.
opaque token : Nat := 7
theorem tokenEq : token = token := rfl
noncomputable def castBool := Eq.rec (motive := fun _ _ => Bool) true tokenEq
theorem fallback : castBool = true := by decide

run_meta do
  for n in [``plain, ``reverted, ``localInst, ``smallFin.bound, ``midpoint, ``fallback] do
    let some (.thmInfo thm) := (← getEnv).find? n | throwError "expected theorem"
    let some pf := thm.value.find? (·.isAppOfArity ``of_decide_eq_true 3)
      | throwError "unexpected proof for {n}"
    unless pf.appArg!.isAppOfArity ``id 2 && pf.appArg!.appArg! == reflBoolTrue do
      throwError "unexpected proof hint for {n}"

/--
warning: exponent 10 exceeds the threshold 2, exponentiation operation was not evaluated, use `set_option exponentiation.threshold <num>` to set a new threshold
-/
#guard_msgs in
set_option exponentiation.threshold 2 in
example : (2 ^ 10 : Nat) = 1024 := by decide

/--
warning: exponent 65 exceeds the threshold 64, exponentiation operation was not evaluated, use `set_option exponentiation.threshold <num>` to set a new threshold
-/
#guard_msgs in
set_option exponentiation.threshold 64 in
example : (2 ^ 65 : Nat) = 36893488147419103232 := by decide

/--
warning: shift amount 9 exceeds the threshold 3, left shift operation was not evaluated, use `set_option shiftLeft.threshold <num>` to set a new threshold
-/
#guard_msgs in
set_option shiftLeft.threshold 3 in
example : (1 <<< 9 : Nat) = 512 := by decide

/--
warning: exponent 10 exceeds the threshold 2, exponentiation operation was not evaluated, use `set_option exponentiation.threshold <num>` to set a new threshold
-/
#guard_msgs in
set_option exponentiation.threshold 2 in
example : ((-2 : Int) ^ 10) = 1024 := by decide

set_option exponentiation.threshold 64 in
run_meta do
  let bvLit ← mkDecide (← mkEq (mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 100) (mkRawNatLit 1))
    (mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 100) (mkRawNatLit 1)))
  unless (← Elab.Tactic.decideVM bvLit) == .undef do
    throwError "expected BitVec width > exponentiation.threshold to return .undef"
  let intPow ← mkDecide (← mkEq (mkApp2 (mkConst ``Int.pow) (toExpr (2 : Int)) (mkRawNatLit 65))
    (mkApp2 (mkConst ``Int.pow) (toExpr (2 : Int)) (mkRawNatLit 65)))
  unless (← Elab.Tactic.decideVM intPow) == .undef do
    throwError "expected Int.pow > exponentiation.threshold to return .undef"

set_option shiftLeft.threshold 3 in
run_meta do
  let u64Shift ← mkDecide (← mkEq (mkApp2 (mkConst ``UInt64.shiftLeft) (toExpr (1 : UInt64)) (toExpr (10 : UInt64)))
    (toExpr (1024 : UInt64)))
  unless (← Elab.Tactic.decideVM u64Shift) == .undef do
    throwError "expected UInt64.shiftLeft with shiftLeft.threshold < 64 to return .undef"

set_option shiftLeft.threshold 64 in
run_meta do
  let bvShift ← mkDecide (← mkEq
    (mkApp3 (mkConst ``BitVec.shiftLeft) (mkRawNatLit 128)
      (mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 128) (mkRawNatLit 1)) (mkRawNatLit 80))
    (mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 128) (mkRawNatLit 0)))
  unless (← Elab.Tactic.decideVM bvShift) == .undef do
    throwError "expected BitVec.shiftLeft > shiftLeft.threshold to return .undef"

-- The exponent and shift can depend on a run-time argument.
def powerAt (n : Nat) := (2 : Nat) ^ (n + 1)
def shiftAt (n : Nat) := (1 : Nat) <<< (n + 1)

run_meta do
  let env := (← getEnv).toKernelEnv
  let decls := Kernel.VM.Decls.custom env.find? 64 8
  for (fn, limit) in [(``powerAt, 64), (``shiftAt, 8)] do
    for i in [limit - 1, limit] do
      let x := mkApp (mkConst fn) (mkRawNatLit i)
      let e := mkApp2 (mkConst ``Nat.beq) x (mkRawNatLit (2 ^ (i + 1)))
      unless Kernel.VM.Core.evaluate decls e == (if i < limit then .true else .undef) do
        throwError "elaborator threshold ignored for {e}"
      unless Kernel.VM.Core.evaluate env e == .true do throwError "unexpected kernel result for {e}"

-- The layout depends on whether the modulus is zero. Checking the exponent
-- must preserve the information that a positive base gives a positive modulus.
def Residue : Nat → Type
  | 0 => Int
  | n+1 => Fin (n+1)

def residue : (m : Nat) → Nat → Residue m
  | 0, x => (x : Int)
  | n+1, x => (⟨x % (n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (n+1))

def sameResidue : (m : Nat) → Residue m → Residue m → Bool
  | 0, x, y => @BEq.beq Int _ x y
  | n+1, x, y => @BEq.beq (Fin (n+1)) _ x y

def congruent (n : Nat) := sameResidue (2^n) (residue (2^n) 5) (residue (2^n) 1)

set_option exponentiation.threshold 64 in
run_meta do
  for (n, expected) in [(2, LBool.true), (3, .false), (65, .undef)] do
    let e := mkApp (mkConst ``congruent) (mkRawNatLit n)
    unless (← Elab.Tactic.decideVM e) == expected do
      throwError "unexpected VM answer for {e}, expected {expected}"

-- Non-standard `Meta.Config` reduction settings must cleanly bail out (`LBool.undef`) in `decideVM`.
run_meta do
  let e := mkApp (mkConst ``congruent) (mkRawNatLit 2)
  unless (← Elab.Tactic.decideVM e) == .true do
    throwError "expected standard Meta.Config decideVM to return .true"
  for modCfg in [
    fun (c : Meta.Config) => { c with beta := false },
    fun c => { c with iota := false },
    fun c => { c with zeta := false },
    fun c => { c with zetaDelta := false },
    fun c => { c with zetaHave := false },
    fun c => { c with proj := .no },
    fun c => { c with etaStruct := .none },
    fun c => { c with proofIrrelevance := false },
    fun c => { c with stringLitToCtor := false }
  ] do
    let r ← withConfig modCfg (Elab.Tactic.decideVM e)
    unless r == .undef do
      throwError "expected decideVM to bail out (.undef) under modified Meta.Config, got {r}"
