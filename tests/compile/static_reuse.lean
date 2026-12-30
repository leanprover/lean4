module

/-! Exercise a static byte and a static unit return following potentially failing IO calls. -/

-- Keep IO results boxed so the C emitter sees the final constructor.
set_option compiler.unboxResults false

@[noinline] private def readNext (r : IO.Ref Nat) : IO Nat := do
  let n ← r.get
  r.set (n+1)
  if n % 5 == 0 then throw <| IO.userError "multiple of five"
  return n

@[noinline] private def readByte (r : IO.Ref Nat) : IO UInt8 := do
  return (← readNext r).toUInt8

@[noinline] private def ignoreValue (r : IO.Ref Nat) : IO Unit := do
  discard <| readNext r

public def main : IO Unit := do
  let r ← IO.mkRef 0
  for n in [:1024] do
    let out ← try
      if n % 2 == 0 then
        pure (some (← readByte r))
      else
        ignoreValue r
        pure (some 0)
      catch _ => pure none
    let expect := if n % 5 == 0 then none else some (if n % 2 == 0 then n.toUInt8 else 0)
    unless out == expect && (← r.get) == n+1 do throw <| IO.userError "incorrect IO result"
