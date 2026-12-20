/-!
Regression test for #17170: when `split` fails on a goal that is a conjunction or structure,
the hint suggests `constructor` rather than `cases`.
-/

/--
error: Tactic `split` failed: Could not split an `if` or `match` expression in the goal

Hint: If you meant to split this conjunction into its components, use the `constructor` tactic instead

Hint: Use `set_option trace.split.failure true` to display additional diagnostic information

⊢ False ∧ False
-/
#guard_msgs in
example : False ∧ False := by
  split

/--
error: Tactic `split` failed: Could not split an `if` or `match` expression in the goal

Hint: If you meant to split this structure into its components, use the `constructor` tactic instead

Hint: Use `set_option trace.split.failure true` to display additional diagnostic information

α : Sort u_1
R : α → α → Prop
⊢ Equivalence R
-/
#guard_msgs in
example {α} (R : α → α → Prop) : Equivalence R := by
  split
