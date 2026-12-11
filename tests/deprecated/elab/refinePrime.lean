/-!
Tests the deprecation warnings of `refine'` and the tactics built on it (`refine_lift'`, `have'` and
`let'`), and the replacements suggested for `have'` and `let'`.
-/

-- Enabled to check the deprecation warnings and suggested replacements.
set_option linter.deprecated.syntax true

/--
warning: syntax 'Lean.Parser.Tactic.refine'' has been deprecated: use `refine` instead, writing `?_` for the holes that should become new goals

Note: This linter can be disabled with `set_option linter.deprecated.syntax false`
-/
#guard_msgs in
example (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  refine' ⟨_, _⟩
  · exact hp
  · exact hq

/--
warning: syntax 'Lean.Parser.Tactic.tacticRefine_lift'_' has been deprecated: use `refine_lift` instead

Note: This linter can be disabled with `set_option linter.deprecated.syntax false`
-/
#guard_msgs in
example : Nat := by
  refine_lift' Nat.succ ?_
  exact 0

/--
warning: syntax 'Lean.Parser.Tactic.tacticHave'' has been deprecated: use `have` instead

Hint: Replace the deprecated syntax:
  have'̵ h : 1 = 1 := rfl

Note: This linter can be disabled with `set_option linter.deprecated.syntax false`
-/
#guard_msgs in
example : 1 = 1 := by
  have' h : 1 = 1 := rfl
  exact h

/--
warning: syntax 'Lean.Parser.Tactic.tacticLet'__' has been deprecated: use `let` instead

Hint: Replace the deprecated syntax:
  let'̵ x := 1

Note: This linter can be disabled with `set_option linter.deprecated.syntax false`
-/
#guard_msgs in
example : Nat := by
  let' x := 1
  exact x

/-! Natural holes that `have'` does not solve become new goals, unlike with `have`. -/

set_option linter.deprecated.syntax false in
example : True := by
  have' h : ∃ x : Nat, x = x := ⟨_, rfl⟩
  · trivial
  · exact 0
