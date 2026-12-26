module

import Lean

/-! Run with `lean KernelAlignment.lean`. The kernel decides bounded quantifiers
over optional alignments and sizes. Each generated table contains twelve entries. -/

set_option Elab.async false
set_option maxHeartbeats 0

structure Entry where
  alignment : Option Int
  size : Option Nat
  deriving Lean.ToExpr

-- Vary the sizes so reduction cannot reuse a single table's result.
noncomputable def tables : List (List Entry) := by_elab
  return Lean.toExpr <| (List.range 200).map fun i =>
    (List.range 12).map fun j =>
      let a := 2 ^ (j % 5)
      Entry.mk (some (Int.ofNat a)) (some (a * (12 * i + j + 1)))

#time example : ∀ table ∈ tables, ∀ entry ∈ table,
    ∀ a ∈ entry.alignment, ∀ n ∈ entry.size, 0 < a ∧ a ∣ (n : Int) := by
  decide +kernel
