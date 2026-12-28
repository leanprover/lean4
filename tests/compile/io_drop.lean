module

/-! Exercise local workers whose borrowed argument is dropped before inspecting the result. -/

@[noinline] public def checkedSize (xs : @& Array Nat) : IO Nat := do
  if xs.isEmpty then throw <| IO.userError "empty"
  return xs.size + 1

@[noinline] public def callSize (n : Nat) : IO Bool := do
  let r ← checkedSize #[n, n]
  return r > 1

@[noinline] public def first? (xs : @& Array Nat) : Option Nat :=
  if xs.isEmpty then none else some xs[0]!

public def positive (n : Nat) : Bool :=
  match first? #[n] with
  | none => false
  | some x => x > 0

public def escape (n : Nat) : IO Nat := checkedSize #[n]

@[noinline] def callEmpty (n : Nat) : IO Bool := do
  let r ← checkedSize (if n == 0 then #[] else #[n])
  return r > 1

public def main : IO Unit := do
  for i in [:100] do
    let n := 2^100 + i
    unless (← callSize n) && (← callEmpty n) && (← escape n) == 2 && positive n && !positive 0 do
      throw <| IO.userError "result"
  let caught ← try
    discard <| callEmpty 0
    pure false
  catch e => pure (e.toString == "empty")
  unless caught do throw <| IO.userError "lost error"
