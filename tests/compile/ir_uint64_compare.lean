module
import Init

/-! Interpreted unsigned comparisons and word truncation at machine word boundaries. -/

@[noinline] private def classify (x y : UInt64) : Nat × USize :=
  let k := if x == y then 11 else if x < y then 22 else 33
  (if y ≤ x then k + 1 else k, x.toUSize)

public def main : IO Unit := do
  let ns := #[0, 1, 2^32-1, 2^32, 2^63-1, 2^63, 2^64-1]
  for _ in [:32] do
    for x in ns do
      for y in ns do
        let k := if x == y then 12 else if x < y then 22 else 34
        unless classify x.toUInt64 y.toUInt64 == (k, x.toUSize) do
          throw <| IO.userError s!"wrong comparison of {x} and {y}"
