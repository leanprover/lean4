module
public import Lean
public meta import Lean.Elab.Tactic.Try

/-!
Check that `try?` gives each tactic a fresh heartbeat budget, filters out tactics that time out,
and lets `attempt_all` continue to the next suggestion.
-/

open Lean Meta Elab Tactic Try

-- Define an opaque proposition that built-in tactics (including solve_by_elim) won't solve
opaque CustomGoal : Prop
axiom customGoalHolds : CustomGoal

elab "expensive_meta_tactic" : tactic => do
  -- Keep the cost between the two budgets independently of elaborator allocations.
  IO.addHeartbeats (250 * 1000)
  evalTactic (← `(tactic| exact customGoalHolds))

-- Verify that expensive_meta_tactic actually consumes heartbeats:
-- It times out at 100 heartbeats
set_option maxHeartbeats 100 in
/--
error: (deterministic) timeout at `«tactic execution»`, maximum number of heartbeats (100) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
example : CustomGoal := by
  expensive_meta_tactic

-- It succeeds with 500 heartbeats (establishes threshold)
set_option maxHeartbeats 500 in
#guard_msgs in
example : CustomGoal := by
  expensive_meta_tactic

-- Now register it as a try? suggestion along with a cheap alternative
@[local try_suggestion 900]
meta def expensiveSolver (_ : MVarId) (_ : Try.Info) : MetaM (Array (TSyntax `tactic)) := do
  return #[← `(tactic| expensive_meta_tactic)]

@[local try_suggestion 700]
meta def cheapSolver (_ : MVarId) (_ : Try.Info) : MetaM (Array (TSyntax `tactic)) := do
  return #[← `(tactic| exact customGoalHolds)]


-- With 100 heartbeats
-- expensive_meta_tactic should be filtered out from try? suggestions
-- Only `customGoalHolds`` should appear
set_option maxHeartbeats 100 in
/--
info: Try this:
  [apply] exact customGoalHolds✝
-/
#guard_msgs in
example : CustomGoal := by
  try?

-- With 500 heartbeats, both should appear.
/--
info: Try these:
  [apply] expensive_meta_tactic
  [apply] exact customGoalHolds✝
-/
#guard_msgs in
set_option maxHeartbeats 500 in
example : CustomGoal := by
  try?
