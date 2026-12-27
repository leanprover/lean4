module

/-! Exercise zero-trip, shared-entry and snapshotting loops over an array. -/

@[noinline] def grow (xs : Array Nat) : Nat → Array Nat
  | 0 => xs
  | n + 1 => grow (xs.push n) n

@[noinline] def change (xs : Array Nat) (i : Nat) : Array Nat :=
  if h : i < xs.size then change (xs.set i (xs[i] + 1) h) (i + 1) else xs
termination_by xs.size - i
decreasing_by simp; omega

@[noinline] def save (xs : Array Nat) (ys : List (Array Nat)) : Nat → List (Array Nat)
  | 0 => xs :: ys
  | n + 1 => save (xs.push n) (xs :: ys) n

public def main : IO Unit := do
  let xs := #[2^99, 2^100]
  unless grow xs 0 == xs && change xs 2 == xs do throw <| IO.userError "zero trips"
  let ys := grow xs 256
  let zs := change ys 0
  unless xs == #[2^99, 2^100] && ys == xs ++ (List.range 256).reverse.toArray &&
      zs == ys.map (· + 1) do throw <| IO.userError "shared input or wrong update"
  unless save #[] [] 3 == [#[2, 1, 0], #[2, 1], #[2], #[]] do
    throw <| IO.userError "snapshot"
