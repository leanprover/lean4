module

import Init

/-! Exercise borrowed natural-number primitives on immediate and heap values in the IR interpreter. -/

@[noinline] private def comparisons (a b : Nat) : List Bool :=
  [Nat.beq a b, decide (a = b), Nat.ble a b, decide (a ≤ b), decide (a < b)]

@[noinline] private def arithmetic (a b : Nat) : Nat × Nat × Nat :=
  (a + b, a - b, b - a)

@[noinline] private def check (a b sum diff : Nat) : IO Unit := do
  unless comparisons a a == [true, true, true, true, false] do
    throw <| IO.userError "equality"
  unless comparisons a b == [false, false, true, true, true] do
    throw <| IO.userError "less than"
  unless comparisons b a == [false, false, false, false, false] do
    throw <| IO.userError "greater than"
  unless arithmetic a b == (sum, 0, diff) && arithmetic b a == (sum, diff, 0) do
    throw <| IO.userError "addition or truncated subtraction"

public def main : IO Unit := do
  check 0 3 3 3
  check 1 9223372036854775807 9223372036854775808 9223372036854775806
  check 7 18446744073709551616 18446744073709551623 18446744073709551609
  let big ← IO.mkRef (2 ^ 100 : Nat)
  let a ← big.get
  check a (a * 2) (a * 3) a
  unless (← big.get) == 2 ^ 100 do throw <| IO.userError "borrowed argument changed"
