module

/-! Exercise array element transfer with unique, shared, persistent and aliased values. -/

@[noinline] def natural (xs : Array Nat) (i x : Nat) (h : i < xs.size) :=
  let v := xs[i]
  let ys := xs.set i x
  (v, ys)

@[noinline] def machine (xs : Array Nat) (i : USize) (x : Nat) (h : i.toNat < xs.size) :=
  let v := xs.uget i h
  let ys := xs.uset i x h
  (v, ys)

@[noinline] def otherSlot (xs : Array Nat) (i j x : Nat) (hi : i < xs.size) (hj : j < xs.size) :=
  let v := xs[i]
  let ys := xs.set j x
  (v, ys)

@[noinline] def nested (xs : Array (Array Nat)) (i x : Nat) :=
  xs.modify i fun ys => ys.push x

@[noinline] def modifyUnique (xs : Array (Array Nat)) (i x : Nat) :=
  xs.modify i fun row => (dbgTraceIfShared "unexpectedly shared row" row).push x

@[noinline] def shared (xs : Array Nat) (i : Nat) (h : i < xs.size) :=
  let v := xs[i]
  (v, xs.set i v)

def fixed := #[2^96, 7]

@[noinline] def clearWord (xs : Array Nat) (i : USize) (h : i.toNat < xs.size) :=
  let v := xs.uget i h
  (v, xs.uset i 0 h)

@[noinline] def updateRows (xs : Array (Array Nat)) (n : Nat) :=
  xs.map fun row => row.push n

public def main : IO Unit := do
  for n in [5, 2^88, 2^256] do
    let (a, xs) := natural #[n, n + 1] 0 (n + 3) (by simp)
    unless (a, xs) == (n, #[n + 3, n + 1]) do throw <| IO.userError "fresh"
    let ys := #[n, n + 1]
    let (b, zs) := machine ys 1 (n + 6) (by simp [ys])
    unless (b, zs) == (n + 1, #[n, n + 6]) && ys == #[n, n + 1] do throw <| IO.userError "shared"
    unless natural fixed 0 n (by simp [fixed]) == (2^96, #[n, 7]) && fixed == #[2^96, 7] do
      throw <| IO.userError "persistent"
    unless otherSlot ys 0 1 0 (by simp [ys]) (by simp [ys]) == (n, #[n, 0]) do
      throw <| IO.userError "distinct slots"
    unless shared ys 1 (by simp [ys]) == (n + 1, ys) do throw <| IO.userError "alias"
    let (old, same) := natural ys 0 n (by simp [ys])
    unless old == n && same == ys do throw <| IO.userError "aliased replacement"
    unless modifyUnique #[#[n]] 0 n == #[#[n, n]] do throw <| IO.userError "unique row"
    let rows := #[ys, ys]
    unless nested rows 0 n == #[ys.push n, ys] && nested rows 3 n == rows do
      throw <| IO.userError "nested"
    unless clearWord ys 1 (by simp [ys]) == (n + 1, #[n, 0]) && ys == #[n, n + 1] do
      throw <| IO.userError "shared clear"
    unless clearWord #[n, 1] 0 (by simp) == (n, #[0, 1]) do
      throw <| IO.userError "fresh clear"
    unless updateRows rows n == #[ys.push n, ys.push n] && rows == #[ys, ys] do
      throw <| IO.userError "shared map"
    unless updateRows #[#[n+2], #[n+1]] n == #[#[n+2, n], #[n+1, n]] do
      throw <| IO.userError "fresh map"
