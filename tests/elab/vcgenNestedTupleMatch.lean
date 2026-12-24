import Std.WP

set_option sym.debug true

/-!
Regression test for `vcgen` on a nested `match` over a tuple variable. For `r : Nat × Nat × Nat`,
the postcondition `match r with | (_, _, o) => x = o + 0` is a `Prod.casesOn r` whose alternative
is a `Prod.casesOn` on the second component of `r`. Iota reduction of the outer `Prod.casesOn`
uses structure eta and gives that second component as the kernel projection `r.2`. `vcgen` folds
`r.2` to `Prod.snd r` before it simplifies the reduced postcondition.
-/

set_option experimental.vcgen true

open Std.WP Lean.Order

example (r : Nat × Nat × Nat) :
    ⦃ True ⦄ (pure r.2.2 : Id Nat) ⦃ fun x => match r with | (_, _, o) => x = o + 0 ⦄ := by
  vcgen with finish

/-! The same nested `match` in the loop invariant of a `for` loop whose state is a triple. -/

def bumpFirst (n : Nat) (s₀ : Nat × Nat × Nat) : Id (Nat × Nat × Nat) := do
  let mut s := s₀
  for _ in [0:n] do
    s := (s.1 + 1, s.2.1, s.2.2)
  return s

example (n : Nat) (s₀ : Nat × Nat × Nat) :
    ⦃ True ⦄ bumpFirst n s₀ ⦃ fun r => match r with | (_, b, c) => b = s₀.2.1 ∧ c = s₀.2.2 ⦄ := by
  unfold bumpFirst
  vcgen invariants
  | inv1 => fun _ _ s => match s with | (_, b, c) => b = s₀.2.1 ∧ c = s₀.2.2
  with finish
