module

/-! Direct application of closed functions and the fallback for under- and oversaturation. -/

@[noinline, nospecialize] def callFour {α : Type}
    (f : Nat → Nat → Nat → Nat → α) := f 1 2 3 4
@[noinline, nospecialize] def callTwo {α : Type} (f : Nat → Nat → α) := f 1 2

@[noinline] def joinFour (w x y z : Nat) := 1000*w + 100*x + 10*y + z
@[noinline] def joinFive (w x y z t : Nat) := 10 * joinFour w x y z + t
@[noinline] def keepTwo (a b : Nat) := 10*a + b
@[noinline, nospecialize] def returnFn {α : Type} (f : α) := f
@[noinline] def split (a b : Nat) := returnFn (joinFour a b)

public def main : IO Unit := do
  unless callTwo keepTwo == 12 && callFour joinFour == 1234 do
    throw <| IO.userError "wrong saturated call"
  unless callTwo joinFour 3 4 == 1234 && callFour joinFive 5 == 12345 do
    throw <| IO.userError "wrong partial call"
  unless callFour split == 1234 && callFour (joinFive 5) == 51234 do
    throw <| IO.userError "wrong closure call"
