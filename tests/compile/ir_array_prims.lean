module

import Init

/-! Check size, owned and borrowed array reads, including a heap-allocated fallback after a panic. -/

@[noinline] private def readOwned (s : String) (i : Nat) : String :=
  let xs := #[s]
  if h : i < xs.size then xs[i] else ""

@[noinline] private def readChecked (s : String) (i : Nat) (fallback : String) : String :=
  let xs := #[s]
  let _ : Inhabited String := ⟨fallback⟩
  xs[i]!

@[noinline] private def readLength (xs : Array String) (i : Nat) : Nat :=
  if h : i < xs.size then xs[i].length else 0

@[noinline] private def checkedLength (xs : Array String) (i : Nat) (fallback : String) : Nat :=
  let _ : Inhabited String := ⟨fallback⟩
  xs[i]!.length

public def main (args : List String) : IO Unit := do
  let n := args.length
  let s := "element" ++ toString n
  let fallback := "default value " ++ toString n
  let xs := (Array.emptyWithCapacity 8).push s
  unless xs.size == 1 && readOwned s n == "element0" && readLength xs n == 8 do
    throw <| IO.userError "bounded index"
  for i in [n, n + 1, 2 ^ (80 + n)] do
    let expected := if i == n then s else fallback
    unless readChecked s i fallback == expected && checkedLength xs i fallback == expected.length do
      throw <| IO.userError "checked index"
  unless readLength #[] n == 0 && xs == #["element0"] && fallback == "default value 0" do
    throw <| IO.userError "borrowed input changed"
