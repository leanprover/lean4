module

/-! Check that reading a projected field does not mutate it or discard the rest of the reference. -/

@[noinline] def readField {σ} (r : ST.Ref σ ((Nat × Array Nat) × Nat)) : ST σ (Array Nat) := do
  return (← r.get).1.2

@[noinline] def readNumber {σ} (r : ST.Ref σ ((Nat × Array Nat) × Nat)) : ST σ Nat := do
  return (← r.get).2

@[noinline] def readDeep {σ} (r : ST.Ref σ (((Nat × Array Nat) × Nat) × Nat)) : ST σ (Array Nat) := do
  return (← r.get).1.1.2

public def main : IO Unit := do
  for i in [:128] do
    let ok := runST fun _ => do
      let r ← ST.mkRef ((i, #[i]), i+1)
      let deep ← ST.mkRef ((← r.get), i+2)
      let ys := (← readDeep deep).push (i+1)
      let xs := (← readField r).push (i+2)
      let n ← readNumber r
      let before ← r.get
      r.set ((i+1, #[]), 0)
      return ys == #[i, i+1] && (← readDeep deep) == #[i] &&
        xs == #[i, i+2] && n == i+1 && before == ((i, #[i]), i+1) &&
        (← readField r).isEmpty && (← readNumber r) == 0
    unless ok do throw <| IO.userError "incorrect projection from reference"
