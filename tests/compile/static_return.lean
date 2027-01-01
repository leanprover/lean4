module

/-! Ensure sharing a constant result never bypasses IO or aliases a dynamically chosen value. -/

-- Keep IO results boxed so the C emitter sees the final constructor.
set_option compiler.unboxResults false

@[noinline] private def record (r : IO.Ref Nat) (n : Nat) : IO Unit := r.set n

@[noinline] private def lookup (r : IO.Ref Nat) (hit : Bool) : IO (Option Nat) := do
  let n ← r.get
  r.set (n+1)
  if hit then return some n
  return none

@[noinline] private def check (r : IO.Ref Nat) (n : Nat) : IO Bool := do
  if n == (← r.get) then return true
  return false

public def main : IO Unit := do
  let r ← IO.mkRef 0
  for i in [:1000] do
    record r (i + 1)
    unless (← lookup r false) == none do throw <| IO.userError "unexpected hit"
    unless (← lookup r true) == some (i + 2) do throw <| IO.userError "wrong payload"
    unless (← check r (i + 3)) && !(← check r i) do throw <| IO.userError "wrong flag"
