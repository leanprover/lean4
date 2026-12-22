/-!
Checks that a `match` over every constructor of an inductive type compiles to a C `switch` with a
case for each constructor and an unreachable default, for an enumeration and for a type with fields.
A `match` that returns the constructor index then compiles to a conversion without a branch (#2033).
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

inductive Info where
  | default | implicit | strictImplicit | instImplicit

@[noinline] def Info.toUInt64 : Info → UInt64
  | .default => 0
  | .implicit => 1
  | .strictImplicit => 2
  | .instImplicit => 3

@[noinline] def Info.idxToUInt64 (i : Info) : UInt64 :=
  i.ctorIdx.toUInt64

def main : IO Unit := do
  IO.println ([Color.red, .green, .blue, .black].map Color.code)
  IO.println ([Shape.circle 2, .rect 3 4, .tri 1 2 3].map Shape.size)
  for i in [Info.default, .implicit, .strictImplicit, .instImplicit] do
    IO.println s!"{i.toUInt64} {i.idxToUInt64}"
