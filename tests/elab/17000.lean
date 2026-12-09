/-! Regression test for issue #17000 which touches on LCNF specialization confusion -/

def Rd (α : Type) : Type := (Nat → Nat) → α

instance : Monad Rd where
  pure a := fun _ => a
  bind x f := fun r => f (x r) r

def ask : Rd (Nat → Nat) := fun r => r

def loop [Monad m] (env : m (Nat → Nat)) : Nat → (Nat → Nat) → m Nat
  | 0, k => do
    let r ← env
    return k 1 * 10 + r 1
  | n + 1, k => loop env n (k ∘ k)

def both (k r : Nat → Nat) : Nat × Rd Nat :=
  (
    loop ask 0 k r,
    loop ask 0 (· + 5)
  )

theorem loop_val : loop ask 0 (· + 3) (· + 5) = 46 := by decide

/-- info: 46 -/
#guard_msgs in
#eval (loop ask 0 (· + 3) (· + 5))
