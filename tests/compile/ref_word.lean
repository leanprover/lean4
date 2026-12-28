module

/-! Read local and shared scalar references and observe publication by a Boolean flag. -/

@[noinline] def readShort (r : IO.Ref UInt16) : BaseIO UInt16 := r.get

public def main : IO Unit := do
  let ready ← IO.mkRef false
  let word ← IO.mkRef (65535 : UInt16)
  let byte ← IO.mkRef (255 : UInt8)
  unless (← readShort word) == 65535 do throw <| IO.userError "bad local short"
  let task ← IO.asTask (prio := .dedicated) do
    for _ in [:1000] do
      let v ← readShort word
      unless v == 65535 || v ≤ 2000 do throw <| IO.userError "invalid shared short"
    while !(← ready.get) do IO.sleep 1
    unless (← readShort word) == 2000 && (← byte.get) == 42 do
      throw <| IO.userError "failed to observe published writes"
  for i in [:2001] do word.modify fun _ => i.toUInt16
  byte.set 42
  ready.set true
  IO.ofExcept task.get
