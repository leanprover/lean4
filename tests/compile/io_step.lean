module

/-! Test fallible IO workers with immediate values, heap data, nested options and forwarded errors. -/

@[noinline] def divide (n : Nat) : IO Nat := do
  if n == 0 then throw <| IO.userError "zero"
  return n+1

@[noinline] def large (n : Nat) : IO Bool := do
  return (← divide n) > 3

@[noinline] def transform (n : Nat) : IO Nat := do
  return (← divide n) + 3

@[noinline] def choose (n : Nat) (f : IO (Option String)) : IO (Option String) := do
  if n == 0 then return ← f
  if n == 1 then return none
  if n == 2 then throw <| IO.userError "two"
  return some (toString n)

@[noinline] def render (n : Nat) (f : IO (Option String)) : IO String := do
  return (← choose n f).getD "missing"

@[noinline] def invoke (f : Nat → IO Nat) (n : Nat) := f n

public def main : IO Unit := do
  for i in [:256] do
    let n := 2^100 + i
    unless (← large n) && !(← large 1) && (← transform n) == n+4 && (← transform (i+1)) == i+5 &&
        (← invoke divide n) == n+1 do
      throw <| IO.userError "number"
    let f := pure (some (toString i))
    unless (← render 0 f) == toString i && (← render 1 f) == "missing" &&
        (← render n f) == toString n do
      throw <| IO.userError "option"
  for (act, msg) in [(large 0 *> pure "", "zero"), (transform 0 *> pure "", "zero"), (render 2 (pure none), "two"),
      (render 0 (throw <| IO.userError "forwarded"), "forwarded")] do
    let caught ← try
      discard act
      pure false
    catch e => pure (e.toString == msg)
    unless caught do throw <| IO.userError "error was lost"
