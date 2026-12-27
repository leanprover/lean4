module

/-! Check success-only IO workers with shared arrays, captured actions and error paths. -/

@[noinline] private def snapshot (r : IO.Ref (Array Nat)) : IO (Array Nat) := do
  let a ← r.get
  r.set (a.push a.size)
  return a

@[noinline] private def nonempty (r : IO.Ref (Array Nat)) : IO Bool := do
  return !(← snapshot r).isEmpty

@[noinline] private def requireLast (r : IO.Ref (Array Nat)) : IO Nat := do
  let some n := (← r.get).back? | throw <| IO.userError "empty"
  return n

@[noinline] private def positive (r : IO.Ref (Array Nat)) : IO Bool := do
  return (← requireLast r) > 0

@[noinline] private def runAction (f : IO (Array Nat)) := f

public def main : IO Unit := do
  let r ← IO.mkRef #[]
  let failed ← try
    discard <| positive r
    pure false
  catch e => pure (e.toString == "empty")
  unless failed do throw <| IO.userError "missing exception"
  for n in [:512] do
    unless (← nonempty r) == (n != 0) && (← positive r) == (n != 0) do
      throw <| IO.userError "wrong result"
  let a ← runAction (snapshot r)
  let b ← snapshot r
  unless a.size == 512 && b == a.push 512 && (← r.get) == b.push 513 do
    throw <| IO.userError "wrong snapshot"
