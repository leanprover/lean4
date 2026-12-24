/-!
Checks that a `match` over every constructor of an inductive type compiles to a C `switch` with a
case for each constructor and an unreachable default, for an enumeration and for a type with fields.
-/

inductive Color where
  | red | green | blue | black

inductive Shape where
  | circle (r : Nat)
  | rect (w h : Nat)
  | tri (a b c : Nat)

@[noinline] def Color.code : Color → Nat
  | .red => 10
  | .green => 20
  | .blue => 30
  | .black => 40

@[noinline] def Shape.size : Shape → Nat
  | .circle r => r
  | .rect w h => w * h
  | .tri a b c => a + b + c

def main : IO Unit := do
  IO.println ([Color.red, .green, .blue, .black].map Color.code)
  IO.println ([Shape.circle 2, .rect 3 4, .tri 1 2 3].map Shape.size)
