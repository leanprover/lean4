module

/-! Keep projected fields alive across writes to local and thread-shared references. -/

structure Data where
  xs : Array Nat
  n : Nat

structure Outer where
  d : Data
  b : UInt8

@[noinline] def nested (r : IO.Ref Outer) : BaseIO (Array Nat) := do return (← r.get).d.xs
@[noinline] def byte (r : IO.Ref Outer) : BaseIO UInt8 := do return (← r.get).b
@[noinline] def previous (r : IO.Ref Outer) (new : Outer) : BaseIO Nat := do
  let old ← r.get
  r.set new
  return old.d.n

@[noinline] def readArray (r : IO.Ref Data) : BaseIO (Array Nat) := do return (← r.get).xs
@[noinline] def readNat (r : IO.Ref Data) : BaseIO Nat := do return (← r.get).n

def check (r : IO.Ref Data) (n : Nat) : IO Unit := do
  r.set ⟨#[n, n + 1], n + 2⟩
  let xs ← readArray r
  let m ← readNat r
  r.set ⟨#[], 0⟩
  unless xs == #[n, n + 1] && m == n + 2 do throw <| IO.userError "invalid field"

public def main : IO Unit := do
  let state ← IO.mkRef (Outer.mk ⟨#[2^100], 2^90⟩ 7)
  let old ← nested state
  let b ← byte state
  let n ← previous state ⟨⟨#[], 0⟩, 8⟩
  unless old == #[2^100] && n == 2^90 && b == 7 && (← byte state) == 8 do
    throw <| IO.userError "invalid nested read"
  let reader ← IO.asTask (prio := .dedicated) do
    for _ in 0...1000 do
      let xs ← nested state
      unless xs.isEmpty || xs == #[2^100] do throw <| IO.userError "invalid nested snapshot"
      unless (← byte state) ≥ 7 do throw <| IO.userError "invalid scalar read"
  for i in 0...1000 do state.set ⟨⟨if i % 2 == 0 then #[] else #[2^100], i⟩, 7⟩
  IO.ofExcept reader.get
  let r ← IO.mkRef (Data.mk #[] 0)
  for n in [7, 2^90] do
    check r n
  let task ← IO.asTask (prio := .dedicated) do
    for n in 0...1000 do
      let xs ← readArray r
      if !xs.isEmpty && xs.size != 2 then throw <| IO.userError s!"invalid read {n}"
  for n in 0...1000 do check r n
  IO.ofExcept task.get
