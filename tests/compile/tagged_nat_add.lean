module

/-! Exercise the carry out of a tagged natural and transitions to heap arithmetic. -/

@[noinline] def addWords (x y : Nat) := x + y
@[noinline] def nextWord (x : Nat) := x.succ

public def main : IO Unit := do
  for k in [31, 63] do
    let b := 2^k
    let m := b - 1
    for (x, y, z) in [(0, m, m), (m, 1, b), (m, 2, b+1), (m, m, 2*b-2),
                      (m-1, m, 2*b-3), (b/2, b/2, b), (b/2, b/2-1, m),
                      (b, m, 2*b-1), (b, b, 2*b)] do
      unless addWords x y == z && addWords y x == z do
        throw <| IO.userError s!"bad sum of {x} and {y}"
    unless nextWord m == b && nextWord (m-1) == m && nextWord b == b+1 do
      throw <| IO.userError "bad successor"
