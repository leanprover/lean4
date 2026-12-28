module

/-! Test forwarding error and success paths through a reset in the continuation. -/

@[noinline] public def checked (n : Nat) : IO Nat := do
  if n == 0 then throw <| IO.userError "zero"
  return n+1

@[noinline] public def add (n : Nat) : IO Nat := do
  return (← checked n) + n

public def forward (n : Nat) : IO Nat := checked n

@[noinline] def run (n : Nat) (other : IO Nat) : IO Nat := do
  if n == 0 then return ← other
  if n == 1 then throw <| IO.userError "one"
  return n+2

@[noinline] def twice (n : Nat) (other : IO Nat) : IO Nat := do
  let v ← run n other
  return v+v

public def main : IO Unit := do
  for i in [:100] do
    let n := i + 2^100
    let f := pure n
    unless (← add n) == 2*n+1 && (← forward n) == n+1 &&
        (← twice 0 f) == 2*n && (← twice n f) == 2*n+4 && (← f) == n do
      throw <| IO.userError "wrong success"
  for (act, msg) in [(add 0, "zero"), (twice 1 (pure 0), "one"),
      (twice 0 (throw <| IO.userError "other"), "other")] do
    let caught ← try
      discard act
      pure false
    catch e => pure (e.toString == msg)
    unless caught do throw <| IO.userError "wrong error"
