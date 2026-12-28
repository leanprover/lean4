module

/-! Exercise every short string length in name comparison without a cached hash precheck. -/

open Lean

@[extern "lean_name_eq_cold"]
private def compareComponents (x y : @& Name) : Bool := x == y

public def main : IO Unit := do
  for n in [:33] do
    let bs := (List.range n).map fun i => if i % 4 == 0 then '\x00' else 'x'
    let a := Name.str .anonymous (String.ofList bs)
    let b := Name.str .anonymous (bs.foldl String.push "")
    unless compareComponents a b do
      throw <| IO.userError s!"unequal components of size {n}"
    for i in [:n] do
      let c := Name.str .anonymous (String.ofList (bs.set i 'y'))
      if compareComponents a c || compareComponents c b then
        throw <| IO.userError s!"missed mismatching byte {i} of {n}"
  for a in ["🐈", "α", "ββ", "λλλ", "7💧8"] do
    let x := Name.str .anonymous a
    let y := Name.str .anonymous (String.ofList a.toList)
    unless compareComponents x y do throw <| IO.userError "different UTF-8 names"
