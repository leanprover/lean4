module

/-! Check both operands at the small natural limit and at machine-word overflow. -/

@[noinline] def mulWords (x y : Nat) := x * y
@[noinline] def tripleWord (x : Nat) := 3 * x

public def main : IO Unit := do
  for k in [31, 63] do
    let b := 2^k
    let m := b - 1
    let q := m / 3
    for (x, y, z) in [(0, m, 0), (1, m, m), (2, b/2, b), (2, b/2-1, b-2),
                      (3, q, m-1), (3, q+1, b+1), (2, m, b+b-2), (3, m, b+b+b-3),
                      (m, m, 2^(2*k) - b - b + 1), (b, b, 2^(2*k)), (b, 0, 0)] do
      unless mulWords x y == z && mulWords y x == z do
        throw <| IO.userError s!"bad product of {x} and {y}"
      unless tripleWord y == y + y + y do
        throw <| IO.userError s!"bad triple of {y}"
