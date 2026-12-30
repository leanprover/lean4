module

/-! Check all 256 byte payloads, effects and both branches of a Boolean result. -/

-- Keep IO results boxed so the C emitter sees the final constructor.
set_option compiler.unboxResults false

@[noinline] private def nextByte (r : IO.Ref Nat) (n : UInt8) : IO UInt8 := do
  r.set n.toNat
  return n + 1

@[noinline] private def smaller (r : IO.Ref Nat) (n : Nat) : IO Bool := do
  return (← r.get) < n

public def main : IO Unit := do
  let r ← IO.mkRef 0
  let mut xs := #[]
  for n in [:256] do
    xs := xs.push (← nextByte r n.toUInt8)
    if (← smaller r n) || !(← smaller r (n+1)) then
      throw <| IO.userError "incorrect Boolean or missing effect"
  for n in [:256] do
    unless xs[n]! == (n + 1).toUInt8 do throw <| IO.userError "incorrect byte"
