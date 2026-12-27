/-!
Tests for the paths through the node of the numeral `0` in the `grind` order solver.
A numeric bound such as `x ≤ 5` is an edge between `x` and this node. The solver does not store
the paths that go through it, so each test below needs such a path to detect an inconsistency,
or to propagate a truth value or an equality.
-/
open Lean Grind Std

/-! Inconsistency. -/

example (x y : Int) : x ≤ 5 → 7 ≤ y → y ≤ x → False := by
  grind -mbtc -lia -linarith -ring (branches := 0)

example (x y : Int) : y ≤ x → x ≤ 5 → 7 ≤ y → False := by
  grind -mbtc -lia -linarith -ring (branches := 0)

example (x y : Int) : 7 ≤ y → y ≤ x → x ≤ 5 → False := by
  grind -mbtc -lia -linarith -ring (branches := 0)

example (x y : Int) : x < 5 → 4 < y → y ≤ x → False := by
  grind -mbtc -lia -linarith -ring (branches := 0)

example (x y a b : Int) : x ≤ a → a ≤ 3 → 5 ≤ b → b ≤ y → y ≤ x → False := by
  grind -mbtc -lia -linarith -ring (branches := 0)

example (x y : Nat) : x ≤ 5 → 7 ≤ y → y ≤ x → False := by
  grind -mbtc -lia -linarith -ring (branches := 0)

example (x y : Rat) : x ≤ 5 → 5 < y → y ≤ x → False := by
  grind -mbtc -lia -linarith -ring (branches := 0)

example [CommRing α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
    (x y : α) : x ≤ 5 → 7 ≤ y → y ≤ x → False := by
  grind -mbtc -lia -linarith -ring (branches := 0)

/-! The path from `i` to `0` goes through the node of the numeral `5`. -/

example (i v : Int) : v = 5 → i ≤ v → 6 ≤ i → False := by
  grind -mbtc -lia -linarith -ring (branches := 0)

example (i v : Int) : i ≤ v → v = 5 → 6 ≤ i → False := by
  grind -mbtc -lia -linarith -ring (branches := 0)

example (i v : Int) (p q : Prop) : (i ≤ 7 → p) → ¬ p ∨ q → ¬ p ∨ ¬ q → v = 5 → i ≤ v → False := by
  grind -mbtc -lia -linarith -ring (branches := 0)

/-! Propagation of `True`: the bounds are asserted after the constraint is internalized. -/

example (x y : Int) (p q : Prop) : (x ≤ y → p) → ¬ p ∨ q → ¬ p ∨ ¬ q → x ≤ 3 → 5 ≤ y → False := by
  grind -mbtc -lia -linarith -ring (branches := 0)

example (x y : Int) (p q : Prop) : (x ≤ y → p) → ¬ p ∨ q → ¬ p ∨ ¬ q → 5 ≤ y → x ≤ 3 → False := by
  grind -mbtc -lia -linarith -ring (branches := 0)

example (x y : Int) (p q : Prop) : (x < y → p) → ¬ p ∨ q → ¬ p ∨ ¬ q → x ≤ 3 → 5 ≤ y → False := by
  grind -mbtc -lia -linarith -ring (branches := 0)

example (x y : Int) (p q : Prop) : (x + 2 ≤ y → p) → ¬ p ∨ q → ¬ p ∨ ¬ q → x ≤ 3 → 5 ≤ y → False := by
  grind -mbtc -lia -linarith -ring (branches := 0)

example (x y a b : Int) (p q : Prop) :
    (x ≤ y → p) → ¬ p ∨ q → ¬ p ∨ ¬ q → x ≤ a → b ≤ y → a ≤ 3 → 5 ≤ b → False := by
  grind -mbtc -lia -linarith -ring (branches := 0)

example (x y : Nat) (p q : Prop) : (x ≤ y → p) → ¬ p ∨ q → ¬ p ∨ ¬ q → x ≤ 3 → 5 ≤ y → False := by
  grind -mbtc -lia -linarith -ring (branches := 0)

example (x y : Rat) (p q : Prop) : (x < y → p) → ¬ p ∨ q → ¬ p ∨ ¬ q → x ≤ 3 → 3 < y → False := by
  grind -mbtc -lia -linarith -ring (branches := 0)

/-! Propagation of `True`: the constraint is internalized after the bounds are asserted. -/

example (x y : Int) (p q : Prop) : x ≤ 3 → 5 ≤ y → ((x ≤ y → p) ∧ (¬ p ∨ q) ∧ (¬ p ∨ ¬ q)) → False := by
  grind -mbtc -lia -linarith -ring (branches := 0)

/-! Propagation of `False`. -/

example (x y : Int) (p q : Prop) : (y ≤ x ∨ p) → ¬ p ∨ q → ¬ p ∨ ¬ q → x ≤ 3 → 5 ≤ y → False := by
  grind -mbtc -lia -linarith -ring (branches := 0)

example (x y : Int) (p q : Prop) : (y ≤ x ∨ p) → ¬ p ∨ q → ¬ p ∨ ¬ q → 5 ≤ y → x ≤ 3 → False := by
  grind -mbtc -lia -linarith -ring (branches := 0)

example (x y : Int) (p q : Prop) : (y ≤ x + 1 ∨ p) → ¬ p ∨ q → ¬ p ∨ ¬ q → 5 ≤ y → x ≤ 3 → False := by
  grind -mbtc -lia -linarith -ring (branches := 0)

example (x y : Int) (p q : Prop) : x ≤ 3 → 5 ≤ y → ((y ≤ x ∨ p) ∧ (¬ p ∨ q) ∧ (¬ p ∨ ¬ q)) → False := by
  grind -mbtc -lia -linarith -ring (branches := 0)

/-! Propagation of equalities between terms that are equal to the same numeral. -/

example (a b : Int) (f : Int → Int) : a ≤ 5 → 5 ≤ a → b ≤ 5 → 5 ≤ b → f a = f b := by
  grind -mbtc -lia -linarith -ring (branches := 0)

example (a b : Int) (f : Int → Int) : a ≤ 5 → b ≤ 5 → 5 ≤ b → 5 ≤ a → f a = f b := by
  grind -mbtc -lia -linarith -ring (branches := 0)

example (a : Int) (f : Int → Int) : a ≤ 5 → 5 ≤ a → f a = f 5 := by
  grind -mbtc -lia -linarith -ring (branches := 0)

example (a : Int) (f : Int → Int) : a ≤ 0 → 0 ≤ a → f a = f 0 := by
  grind -mbtc -lia -linarith -ring (branches := 0)

example (a b : Int) (f : Int → Int) : a < 6 → 4 < a → b < 6 → 4 < b → f a = f b := by
  grind -mbtc -lia -linarith -ring (branches := 0)

example (a b : Nat) (f : Nat → Int) : a ≤ 5 → 5 ≤ a → b ≤ 5 → 5 ≤ b → f a = f b := by
  grind -mbtc -lia -linarith -ring (branches := 0)

example [CommRing α] [LE α] [LT α] [LawfulOrderLT α] [IsPartialOrder α] [OrderedRing α]
    (a b : α) (f : α → Int) : a ≤ 5 → 5 ≤ a → b ≤ 5 → 5 ≤ b → f a = f b := by
  grind -mbtc -lia -linarith -ring (branches := 0)

/-! Propagation of equalities: one direction is a path through `0`. -/

example (x y : Int) (f : Int → Int) : x ≤ 5 → 5 ≤ y → y ≤ x → f x = f y := by
  grind -mbtc -lia -linarith -ring (branches := 0)

example (x y : Int) (f : Int → Int) : y ≤ x → x ≤ 5 → 5 ≤ y → f x = f y := by
  grind -mbtc -lia -linarith -ring (branches := 0)

example (x y z : Int) (f : Int → Int) : y ≤ z → z ≤ x → x ≤ 5 → 5 ≤ y → f x = f z := by
  grind -mbtc -lia -linarith -ring (branches := 0)

/-! The bounds do not imply the goal. -/

example (x y : Int) : 0 ≤ x → x < 4294967296 → 0 ≤ y → y < 4294967296 → True := by
  intros
  fail_if_success have : x ≤ y + 3 := by grind
  trivial

example (x y : Int) (p q : Prop) : (x ≤ y → p) → ¬ p ∨ q → ¬ p ∨ ¬ q → x ≤ 5 → 5 < y + 1 → False := by
  grind -mbtc -lia -linarith -ring (branches := 0)

example (x y : Int) (p : Prop) : (x ≤ y → p) → x ≤ 5 → 4 ≤ y → True := by
  intros
  fail_if_success have : p := by grind -mbtc -lia -linarith -ring (branches := 0)
  trivial
