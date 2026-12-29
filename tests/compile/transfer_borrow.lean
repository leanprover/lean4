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
