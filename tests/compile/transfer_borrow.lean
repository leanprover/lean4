module

/-! Check bucket replacement with unique, shared and aliased slots. -/

@[noinline] def prepend (xs : Array (List Nat)) (i : USize) (v : Nat) (h : i.toNat < xs.size) :=
  let bucket := xs.uget i h
  if bucket.isEmpty then xs else xs.uset i (v :: bucket) h

@[noinline] def other (xs : Array (List Nat)) (i j : USize) (v : Nat) (h : i.toNat < xs.size) (k : j.toNat < xs.size) :=
  let bucket := xs.uget i h
  if bucket.isEmpty then xs else xs.uset j (v :: bucket) k

@[noinline] def modifyBucket (xs : Array (List Nat)) (i v : Nat) (h : i < xs.size) :=
  let b := xs[i]
  if b.isEmpty then xs else
    let ys := xs.set i []
    ys.set i (v :: b) (by simpa [ys])

@[noinline] def move (xs : Array (List Nat)) (vs : List Nat) (i : USize) (h : i.toNat < xs.size) : Array (List Nat) :=
  match vs with
  | [] => xs
  | v :: tail =>
    let b := xs.uget i h
    let ys := xs.uset i (v :: b) h
    move ys tail i (by simpa [ys])

public def main : IO Unit := do
  for n in [5, 2^80, 2^160] do
    let b := [n, n + 1]
    let xs := #[b, b]
    unless prepend xs 0 n (by simp [xs]) == #[n :: b, b] && xs == #[b, b] do
      throw <| IO.userError "shared"
    unless modifyBucket #[[n]] 0 n (by simp) == #[[n, n]] do
      throw <| IO.userError "fresh"
    unless other xs 0 1 n (by simp [xs]) (by simp [xs]) == #[b, n :: b] do
      throw <| IO.userError "other index"
    unless prepend #[[]] 0 n (by simp) == #[[]] do throw <| IO.userError "empty"
    let vs := [n, n+1, n+2]
    let out := move xs vs 0 (by simp [xs])
    unless out == #[vs.reverse ++ b, b] && xs == #[b, b] && vs == [n, n+1, n+2] do
      throw <| IO.userError "shared input or bucket"
    unless move #[[n]] [n+1, n+2] 0 (by simp) == #[[n+2, n+1, n]] do
      throw <| IO.userError "reused list node"
