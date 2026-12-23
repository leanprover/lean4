import Lean

/-!
Issue #17307: `lia` skips a relation as irrelevant when its type argument is wrapped in mdata.
-/

-- `Nat.ble_eq` inherits the `borrowed` mdata from the `@&` arguments of `Nat.ble`.
-- After the `rw`, `h` is `@LE.le [mdata borrowed:1 Nat] instLENat 2 N`.
example (N : Nat) (h : Nat.ble 2 N) : N ≠ 1 := by
  rw [Nat.ble_eq] at h
  lia

example (N : Nat) (h : Nat.ble 2 N) : N ≠ 1 := by
  rw [Nat.ble_eq] at h
  lia -filterFacts

open Lean Meta Elab Tactic in
/-- Wraps every occurrence of the constant `Nat` in the target with empty mdata. -/
elab "add_mdata_type" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← g.getType
    let t' := t.replace fun e => if e.isConstOf ``Nat then some (mkMData {} e) else none
    replaceMainGoal [← g.replaceTargetDefEq t']

-- The borrow annotation is not needed, any mdata on the type triggers it.
example (N : Nat) : 2 ≤ N → N ≠ 1 := by
  add_mdata_type
  intro h
  lia

example (N : Nat) : 2 ≤ N → N ≠ 1 := by
  add_mdata_type
  intro h
  lia -filterFacts
