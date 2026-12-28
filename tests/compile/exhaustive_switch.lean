/-!
Checks that a `match` over every constructor of an inductive type compiles to a C `switch` with a
case for each reachable constructor and an unreachable default, for an enumeration, for a type with
fields and for a type with a constructor that has no values.
A `match` that returns the constructor index then compiles to a conversion without a branch (#2033).
-/

inductive Color where
  | red | green | blue | black

inductive Shape where
  | circle (r : Nat)
  | rect (w h : Nat)
  | tri (a b c : Nat)

inductive Msg where
  | ping
  | num (n : Nat)
  | pair (a b : Nat)
  | never (e : Empty)

@[noinline] def Color.code : Color → Nat
  | .red => 10
  | .green => 20
  | .blue => 30
  | .black => 40

@[noinline] def Shape.size : Shape → Nat
  | .circle r => r
  | .rect w h => w * h
  | .tri a b c => a + b + c

@[noinline] def Msg.sum : Msg → Nat
  | .ping => 1
  | .num n => n
  | .pair a b => a + b
  | .never _ => 1000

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
  IO.println ([Msg.ping, .num 5, .pair 3 4].map Msg.sum)
  for i in [Info.default, .implicit, .strictImplicit, .instImplicit] do
    IO.println s!"{i.toUInt64} {i.idxToUInt64}"
