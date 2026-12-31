module
import Lean
meta import Lean.Kernel.VM.Core

/-!
A partially applied minor premise must be able to ignore the recursive hypothesis.
Counting down from the major premise would exhaust the budget.
-/

def iterateDiv (n : Nat) : Nat := n.rec (fun _ => 0) (fun _ ih x =>
  if x < 10 then 0 else ih (x / 10) + 1) n

def stop (n : Nat) : Nat → Nat :=
  Nat.rec (fun _ => 0) (fun _ ih x => if x = 0 then 1 else ih (x - 1) + 1) n

def divisions := iterateDiv (2 ^ 1023) == 307
def early := stop (2 ^ 64) 0 == 1

open Lean in
run_meta do
  let env := (← getEnv).toKernelEnv
  for (n, fuel) in [(``early, 100), (``divisions, 50000)] do
    unless Kernel.VM.Core.evaluate env (mkConst n) fuel == .true do
      logError m!"forced an unused recursive call in {n}"

example : divisions = true := by decide +kernel
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
example : divisions = true := by decide
