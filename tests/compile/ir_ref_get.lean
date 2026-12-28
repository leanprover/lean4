module
import Init

/-! Read an ST reference repeatedly and keep a snapshot alive across a write. -/

@[noinline] private def step (r : IO.Ref (Array String)) (x : String) : IO (Array String) := do
  let a ← r.get
  r.set ((← r.get).push x)
  return a

public def main (args : List String) : IO Unit := do
  let r ← IO.mkRef #[toString args]
  let mut expected := #[toString args]
  for i in [:128] do
    let x := toString i
    unless (← step r x) == expected do throw <| IO.userError "overwritten snapshot"
    expected := expected.push x
  unless (← r.get) == expected do throw <| IO.userError "stale snapshot"
