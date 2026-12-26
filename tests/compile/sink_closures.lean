module

/-! Exercise captures used in different branches, passed twice to a call, and returned directly. -/

@[noinline, nospecialize] def both (f g : Nat → Nat) (n : Nat) := f n + g (n + 1)

@[noinline] def pair (a b c : Bool) (x y : Nat) : Nat :=
  let f := fun z => x + z
  let g := fun z => y * z
  if !a && !b then 0
  else if c then x
  else both f g 2

@[noinline] def twice (a b c : Bool) (x y : Nat) : Nat :=
  let f := fun z => x + y + z
  if !a && !b then y
  else if c then x
  else both f f 2

@[noinline] def escape (a b c : Bool) (x y : Nat) : Nat → Nat :=
  let f := fun z => x + y + z
  if !a && !b then f
  else if c then fun _ => x
  else fun z => both f (fun w => x * w) z

public def main : IO Unit := do
  for x in [1, 2^128] do
    let y := x + 7
    for a in [false, true] do
      for b in [false, true] do
        for c in [false, true] do
          let skip := !a && !b
          unless pair a b c x y == (if skip then 0 else if c then x else x + 2 + 3*y) do
            throw <| IO.userError "independent closures"
          unless twice a b c x y == (if skip then y else if c then x else 2*(x+y) + 5) do
            throw <| IO.userError "duplicated argument"
          unless escape a b c x y 2 == (if skip then x+y+2 else if c then x else x+y+2 + 3*x) do
            throw <| IO.userError "escaping closure"
