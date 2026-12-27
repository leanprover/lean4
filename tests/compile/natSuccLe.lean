module

/-! Check successor comparisons at the small natural boundary and with arbitrary-precision values. -/

@[noinline] def succLe (x y : Nat) : Bool := decide (x.succ ≤ y)
@[noinline] def addLe (x y : Nat) : Bool := Nat.ble (x + 1) y
@[noinline] def shared (x y : Nat) : Nat × Bool := (x + 1, decide (x + 1 ≤ y))
@[noinline] def byteLe (x y : UInt8) : Bool := decide (x + 1 ≤ y)

public def main : IO Unit := do
  let values := #[0, 1, 2, 2^31 - 1, 2^31, 2^63 - 1, 2^63, 2^64, 2^128, 2^128 + 1]
  for x in values do
    for y in values do
      let expected := decide (x < y)
      unless succLe x y == expected && addLe x y == expected do
        throw <| IO.userError s!"wrong comparison at {x}, {y}"
      unless shared x y == (x + 1, expected) do
        throw <| IO.userError s!"wrong shared result at {x}, {y}"
  unless byteLe 255 0 do throw <| IO.userError "expected wrapping addition"
