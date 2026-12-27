module

/-! Exercise exclusive array writes, capacities, aliased inputs and shared elements. -/

@[noinline] def overwrite (xs : Array Nat) (i j v : Nat) (hi : i < xs.size) (hj : j < xs.size) :=
  (xs.set i v hi).set j (v + 1) (by simpa)

@[noinline] def build (n v : Nat) : Array Nat :=
  let xs : Array Nat := Array.emptyWithCapacity n
  ((xs.push v).push v).push (v + 1)

@[noinline] def snapshot (xs : Array Nat) (v : Nat) :=
  let ys := xs.push v
  (ys, ys.push (v + 1))

public def main : IO Unit := do
  for n in [0, 1, 2, 3, 8] do
    let v := 2^(96 + n)
    let xs := build n v
    let ys := overwrite xs 0 2 (v + 1) (by simp [xs, build]) (by simp [xs, build])
    let (zs, ws) := snapshot ys v
    unless xs == #[v, v, v + 1] && ys == #[v + 1, v, v + 2] &&
        zs == #[v + 1, v, v + 2, v] && ws == #[v + 1, v, v + 2, v, v + 1] do
      throw <| IO.userError "array contents changed"
