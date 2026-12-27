/-!
Regression test for the bounded-quantifier decision procedures `Nat.decidableBallLT`,
`Nat.decidableExistsLT`, and `Nat.decidableExistsLT'`.

These instances run the loops `Nat.allLTTR` and `Nat.anyLTTR`, in compiled code and in kernel
reduction alike, so both are linear in `n`. The loops split long ranges in half, so `by decide`
stays within the default `maxRecDepth`.
-/

-- Compiled path: `decidableBallLT` (bounded `∀` over `Nat`) is linear.
def checkBallLT : Bool := decide (∀ k, k < 2000000 → 0 ≤ k)
/-- info: true -/
#guard_msgs in #eval checkBallLT

-- `decidableForallFin → decidableBallLT` (`∀` over `Fin`).
def checkForallFin : Bool := decide (∀ i : Fin 2000000, 0 ≤ i.val)
/-- info: true -/
#guard_msgs in #eval checkForallFin

-- Correctness of the `∃` instances (`decidableExistsLT`, `decidableExistsFin`,
-- `decidableExistsLT'`); small `n` keeps this fast.
/-- info: true -/
#guard_msgs in #eval decide (∃ k, k < 1000 ∧ k + 1 = 1000)
/-- info: false -/
#guard_msgs in #eval decide (∃ i : Fin 1000, i.val + 1 = 0)
/-- info: true -/
#guard_msgs in #eval decide (∃ k, ∃ _ : k < 1000, k + 1 = 1000)

-- Kernel path: `by decide` proves the same goals.
example : ∀ i : Fin 3, i.val < 3 := by decide
example : ∃ i : Fin 3, i.val = 2 := by decide
example : ¬ ∃ k, k < 4 ∧ k + 1 = 0 := by decide
example : ∀ i, i ≤ 5 → i < 6 := by decide

-- Kernel path at larger `n`, at the default `maxRecDepth`.
example : ∀ i, i < 3000 → i + 0 = i := by decide
example : ∃ k, k < 3000 ∧ k + 1 = 3000 := by decide
example : ∃ k, ∃ _ : k < 3000, k + 1 = 3000 := by decide
example : ∀ i : Fin 3000, i.val < 3000 := by decide
example : ∃ i : Fin 3000, i.val + 1 = 3000 := by decide
example : ∀ i, i < 10000 → i + 0 = i := by decide
