/-! Regression test for #1681: goals created by `refine'` include the variables it introduces. -/

example : Nat → Nat := by
  refine' (fun x => _)
  trace_state
  sorry

example : Nat → Nat := by
  refine' (fun x => ?_)
  trace_state
  sorry
