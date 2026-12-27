module

/-! Keep projected fields alive across writes to local and thread-shared references. -/

structure Data where
  xs : Array Nat
  n : Nat

@[noinline] def readArray (r : IO.Ref Data) : BaseIO (Array Nat) := do return (← r.get).xs
@[noinline] def readNat (r : IO.Ref Data) : BaseIO Nat := do return (← r.get).n

def check (r : IO.Ref Data) (n : Nat) : IO Unit := do
  r.set ⟨#[n, n + 1], n + 2⟩
  let xs ← readArray r
  let m ← readNat r
  r.set ⟨#[], 0⟩
  unless xs == #[n, n + 1] && m == n + 2 do throw <| IO.userError "invalid field"

public def main : IO Unit := do
  let r ← IO.mkRef (Data.mk #[] 0)
  for n in [7, 2^90] do
    check r n
  let task ← IO.asTask (prio := .dedicated) do
    for n in 0...1000 do
      let xs ← readArray r
      if !xs.isEmpty && xs.size != 2 then throw <| IO.userError s!"invalid read {n}"
  for n in 0...1000 do check r n
  IO.ofExcept task.get
