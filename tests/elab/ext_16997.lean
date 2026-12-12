/-!
# Regression test for `ext` tactic with rintro failures not dropping the errors

https://github.com/leanprover/lean4/issues/16997
-/

/-!
Previously this would report "warning: `ext` did not consume the patterns `rfl`" and then
have the "(kernel) declaration has metavariables" error.

Now `ext` commits to rintroing so long as the goal is a pi type.
-/
/--
error: Tactic `subst` failed: invalid equality proof, it is not of the form (x = t) or (t = x)
  Nat

f g : Nat → Nat → Nat
x x✝ : Nat
⊢ f x x✝ = g x x✝
-/
#guard_msgs in
example (f g : Nat → Nat → Nat) : f = g := by
  ext x rfl

/-!
Checking that the pattern is not consumed.
-/
/--
warning: `ext` did not consume the patterns `rfl`

Note: This linter can be disabled with `set_option linter.unusedRCasesPattern false`
---
error: unsolved goals
f g : Nat → Nat
x : Nat
⊢ f x = g x
-/
#guard_msgs in
example (f g : Nat → Nat) : f = g := by
  ext x rfl
