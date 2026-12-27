/-!
Tests that natural holes created before `refine'` are not turned into new goals by it ("goal
tunneling", fixed in #2502). The corresponding test for `refine` is in
`tests/elab_fail/refineFiltersOldMVars.lean`.
-/

axiom neq3 {n} : n ≠ 3

structure Bar where
  x : Nat
  y : x ≠ 3

/-- error: No goals to be solved -/
#guard_msgs in
def bar : Bar := {
  x := _ + 1
  y := by
    refine' neq3 -- does not capture the underscore above
    exact 0
}
