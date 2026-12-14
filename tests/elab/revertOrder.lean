module

/-!
Tests that `revert` preserves the order in which the variables are written (#3028), and falls back
to a dependency-respecting order with a warning when that order is impossible.
-/

/-! The requested order is preserved. -/

example (a b c : Nat) : a * b * c = a * b * c := by
  revert c a b
  guard_target =ₛ ∀ (c a b : Nat), a * b * c = a * b * c
  intro c a b
  rfl

example (a b c : Nat) : a + b + c = a + b + c := by
  revert b a
  guard_target =ₛ ∀ (b a : Nat), a + b + c = a + b + c
  intros
  rfl

/-! Variables already in context order keep the existing behavior, including forward dependencies. -/

example (a : Nat) (_h : a = a) (b : Nat) : a + b = a + b := by
  revert a b
  guard_target =ₛ ∀ (a : Nat), a = a → ∀ (b : Nat), a + b = a + b
  intros
  rfl

/-! Unlisted forward dependencies are reverted after the listed variables. -/

example (a b : Nat) (h : a = b) : b = a := by
  revert b a
  guard_target =ₛ ∀ (b a : Nat), a = b → b = a
  intro b a h
  exact h.symm

/-! An impossible order falls back to a valid one and suggests it. -/

/--
warning: `revert` cannot revert these variables in the requested order, because some of them depend on variables listed after them

Hint: Reorder the variables to match the order used:
  [apply] revert n h
-/
#guard_msgs in
example (n : Nat) (h : n = 0) : n + 0 = 0 := by
  revert h n
  guard_target =ₛ ∀ (n : Nat), n = 0 → n + 0 = 0
  intro n h
  simp [h]

/-! Applying the suggestion yields the same goal, including unlisted hypotheses. -/

/--
warning: `revert` cannot revert these variables in the requested order, because some of them depend on variables listed after them

Hint: Reorder the variables to match the order used:
  [apply] revert n h
-/
#guard_msgs in
example (n : Nat) (_k : n ≤ n) (h : n = 0) : n + 0 = 0 := by
  revert h n
  guard_target =ₛ ∀ (n : Nat), n ≤ n → n = 0 → n + 0 = 0
  intro n k h
  simp [h]

example (n : Nat) (_k : n ≤ n) (h : n = 0) : n + 0 = 0 := by
  revert n h
  guard_target =ₛ ∀ (n : Nat), n ≤ n → n = 0 → n + 0 = 0
  intro n k h
  simp [h]

/-! An unlisted dependency is placed consistently even when the suggested order differs from context order. -/

/--
warning: `revert` cannot revert these variables in the requested order, because some of them depend on variables listed after them

Hint: Reorder the variables to match the order used:
  [apply] revert c x y _h
-/
#guard_msgs in
example (x : Nat) (k : x = x) (y : Nat) (_h : k = k ∧ y = y) (c : Nat) : c = c := by
  revert c _h y x
  guard_target =ₛ ∀ (c x y : Nat) (k : x = x), k = k ∧ y = y → c = c
  intros
  rfl

example (x : Nat) (k : x = x) (y : Nat) (_h : k = k ∧ y = y) (c : Nat) : c = c := by
  revert c x y _h
  guard_target =ₛ ∀ (c x y : Nat) (k : x = x), k = k ∧ y = y → c = c
  intros
  rfl

/-! The requested order is kept for the variables that allow it. -/

/--
warning: `revert` cannot revert these variables in the requested order, because some of them depend on variables listed after them

Hint: Reorder the variables to match the order used:
  [apply] revert c n h
-/
#guard_msgs in
example (n : Nat) (h : n = 0) (c : Nat) : n + c = c := by
  revert c h n
  guard_target =ₛ ∀ (c n : Nat), n = 0 → n + c = c
  intro c n h
  simp [h]

/-! A dependency through a variable that is not listed is also respected. -/

/--
warning: `revert` cannot revert these variables in the requested order, because some of them depend on variables listed after them

Hint: Reorder the variables to match the order used:
  [apply] revert a _h₂
-/
#guard_msgs in
example (a : Nat) (h₁ : a = a) (_h₂ : h₁ = h₁) : True := by
  revert _h₂ a
  guard_target =ₛ ∀ (a : Nat) (h₁ : a = a), h₁ = h₁ → True
  intros
  trivial

/-! The `Zip.lean` pattern from the standard library. -/

/--
warning: `revert` cannot revert these variables in the requested order, because some of them depend on variables listed after them

Hint: Reorder the variables to match the order used:
  [apply] revert x y h
-/
#guard_msgs in
example (x y : Nat) : x + y = y + x := by
  generalize h : x + y = s
  revert h x y
  guard_target =ₛ ∀ (x y : Nat), x + y = s → s = y + x
  intro x y h
  omega
