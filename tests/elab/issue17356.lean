/-!
Regression test for #17356: `casesOnSameCtor` matchers of indexed inductives must record
one `DiscrInfo` per discriminant, otherwise `fun_cases` produces an ill-typed proof term.
-/

inductive Idx : Nat → Type where
  | c0 : Idx 0 | c1 : Idx 1 | c2 : Idx 2 | c3 : Idx 3 | c4 : Idx 4
  | c5 : Idx 5 | c6 : Idx 6 | c7 : Idx 7 | c8 : Idx 8 | c9 : Idx 9
  deriving BEq

example (a b : Idx n) : (a == b) = (a == b) := by
  fun_cases instBEqIdx.beq a b <;> rfl
