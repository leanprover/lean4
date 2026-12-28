module

/-! Exercise truncated subtraction of small naturals and the transition back from a heap value. -/

@[noinline] def diffWords (x y : Nat) := x - y
@[noinline] def prevWord (x : Nat) := x.pred

public def main : IO Unit := do
  for k in [31, 63] do
    let b := 2^k
    let m := b - 1
    for (x, y, z) in [(m, 0, m), (m, 1, b-2), (m, m, 0), (m, b/2, b/2-1),
                      (b, m, 1), (b, b, 0), (2*b, b, b)] do
      unless diffWords x y == z && diffWords y x == 0 do
        throw <| IO.userError s!"bad difference of {x} and {y}"
    unless prevWord 0 == 0 && prevWord 1 == 0 && prevWord b == m && prevWord m == b-2 do
      throw <| IO.userError "bad predecessor"
