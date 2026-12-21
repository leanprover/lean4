/-!
Regression test for #2361: `assumption` assigns the natural hole that `refine'` turned into a goal.
The same test using `refine` is in `tests/elab/2361.lean`.
-/

example {α : Type} {P : α → Prop} (a : α) (h : P a) : ∃ x, P x := by
  refine' ⟨_, ?c⟩
  case c => assumption
