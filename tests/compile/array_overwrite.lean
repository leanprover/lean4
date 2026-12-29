module

/-! Array overwrites in specialized map loops must preserve shared inputs and heap elements. -/

@[noinline] def firsts (xs : Array (Nat × Nat)) := xs.map Prod.fst

@[noinline] def overwrite (xs : Array Nat) (i v : Nat) (h : i < xs.size) :=
  let ys := xs.set i 0
  ys.set i v (by simpa [ys])

@[noinline] def zeroIndex (xs : Array Nat) (v : Nat) (h : 0 < xs.size) :=
  let ys := xs.set 0 0
  ys.set 0 v (by simpa [ys])

@[noinline] def snapshot (xs : Array Nat) (i v : Nat) (h : i < xs.size) :=
  let ys := xs.set i 0
  (ys, ys.set i v (by simpa [ys]))

public def main : IO Unit := do
  unless firsts #[] == #[] do throw <| IO.userError "empty"
  for n in [7, 2^80, 2^120] do
    let xs := #[(n, n+1), (n+1, n)]
    unless firsts xs == #[n, n+1] && xs == #[(n, n+1), (n+1, n)] do
      throw <| IO.userError "shared"
    unless firsts #[(n+2, n), (n+3, n+1)] == #[n+2, n+3] do
      throw <| IO.userError "fresh"
    unless zeroIndex #[n, n+1] (n+2) (by simp) == #[n+2, n+1] do
      throw <| IO.userError "placeholder used as the index"
    unless overwrite #[n, n+1] 0 n (by simp) == #[n, n+1] do
      throw <| IO.userError "aliased element"
    unless snapshot #[n] 0 (n+1) (by simp) == (#[0], #[n+1]) do
      throw <| IO.userError "snapshot"
