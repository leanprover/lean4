module

/-! Keep a snapshot across local and concurrent updates, including multi-threaded take and put. -/

@[noinline] def snapshot (r : IO.Ref (Array Nat)) : BaseIO (Array Nat) := r.get

@[noinline] def update (r : IO.Ref (Array Nat)) (n : Nat) : BaseIO Unit := do
  r.modify (·.push n)

public def main : IO Unit := do
  let n := 2 ^ 127
  let r ← IO.mkRef #[n]
  let first ← snapshot r
  update r 17
  let second ← snapshot r
  let t ← IO.asTask (prio := .dedicated) do
    for i in [:1000] do update r i
  for _ in [:1000] do
    let xs ← snapshot r
    unless xs.size ≥ 2 && xs[0]! == n && xs[1]! == 17 do
      throw <| IO.userError "torn reference"
  IO.ofExcept t.get
  unless first == #[n] && second == #[n, 17] && (← snapshot r).size == 1002 do
    throw <| IO.userError "invalid ownership"
