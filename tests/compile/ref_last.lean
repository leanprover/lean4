module

/-! Check the last reference read with an exclusive cell, shared cell and concurrent writes. -/

@[noinline] def keep (r : IO.Ref (Array Nat)) := r

@[noinline] def finish (r : IO.Ref (Array Nat)) : BaseIO (Array Nat) := do
  (keep r).get

public def main : IO Unit := do
  for n in [0, 2^90] do
    let a ← finish (← IO.mkRef #[n])
    unless a.push 2 == #[n, 2] do throw <| IO.userError "bad unique read"
    let r ← IO.mkRef #[n]
    let s ← finish r
    r.set #[n+1]
    unless s == #[n] && (← finish r) == #[n+1] do throw <| IO.userError "bad shared read"
    let task ← IO.asTask (prio := .dedicated) do
      for _ in [:1000] do
        let a ← finish r
        unless a.size == 1 do throw <| IO.userError "bad concurrent read"
    for i in [:1000] do r.set #[i]
    IO.ofExcept task.get
