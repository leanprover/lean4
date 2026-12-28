module

/-! Check decoded constructor operands, including nested options and mixed object/scalar layouts. -/

private inductive Row where
  | left (name : String)
  | right (name : String)
  | mixed (name : String) (index : USize)

@[noinline] private def makeRow (i : Nat) (s : String) : Row :=
  if i % 3 == 0 then .left s else if i % 3 == 1 then .right s else .mixed s i.toUSize

@[noinline] private def rowPair (i : Nat) : (Option (Option Nat)) × List Nat :=
  (some (if i % 2 == 0 then some i else none), [i, i+1])

#eval show IO Unit from do
  for i in [:1024] do
    let s := toString i
    let ok := match makeRow i s with
      | .left v => i % 3 == 0 && s == v
      | .right v => i % 3 == 1 && s == v
      | .mixed v j => i % 3 == 2 && s == v && j.toNat == i
    unless ok do throw <| IO.userError "invalid constructor"
    let (opt, xs) := rowPair i
    unless opt == some (if i % 2 == 0 then some i else none) && xs == [i, i+1] do
      throw <| IO.userError "invalid pair"
