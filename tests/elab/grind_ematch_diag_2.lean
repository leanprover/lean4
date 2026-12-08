module

public section

/-! This module tests the new grind ematching diagnostics through a small example ported from Viper -/

axiom Slice : Type
axiom Address : Type
axiom Heap : Type

axiom slot : Slice → Nat → Address
axiom lookup : Heap → Address → Nat
axiom next : Address → Address

set_option warn.sorry false


theorem inj : ∀ slice i j, i ≠ j → slot slice i ≠ slot slice j := sorry

grind_pattern inj => slot slice i, slot slice j where
  i =/= j

theorem next_def : ∀ slice i, next (slot slice i) = slot slice (i + 1) := sorry

grind_pattern next_def => slot slice i

axiom heap : Heap
axiom s : Slice
axiom idx : Nat
axiom len : Nat

theorem sorted : ∀ i, i < len → lookup heap (slot s i) ≤ lookup heap (next (slot s i)) := sorry

grind_pattern sorted => lookup heap (slot s i)

#guard_msgs (drop error) in
set_option grind.ematch.diagnostics true in
set_option maxTraceChildren 0 in
example (h1 : idx < len) :
    -- Actually false, but this is a slow failure
    lookup heap (slot s idx) < lookup heap (next (slot s idx)) := by
  grind +verbose
