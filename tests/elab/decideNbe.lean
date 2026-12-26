module
import Lean
import all Init.Data.UInt.Decidable

/-!
Test the elaborator's NbE path for ordinary `decide`, including transparency,
local instances, proof hints, and fallback to elaborator reduction.
-/

open Lean Meta

def twice (n : Nat) := n + n
theorem plain : twice 7 = 14 := by decide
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

run_cmd do
  if (← IO.getEnv "LEAN_KERNEL_NBE").getD "on" == "on" then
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
