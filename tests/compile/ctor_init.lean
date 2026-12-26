module

/-! Check field order and ownership in the constructor layout used by expression applications. -/

inductive Value where
  | a | b | c | d | e
  | node (x y : Array Nat) (data : UInt64)

@[noinline] def make (x y : Array Nat) (data : UInt64) := Value.node x y data

public def main : IO Unit := do
  let mut nodes := #[]
  for i in [:4096] do
    let x := #[i, i+1]
    let y := if i%2 == 0 then x else #[i+2]
    nodes := nodes.push (make x y (0xffff_ffff_ffff_ffff - i.toUInt64))
  for h : i in [:nodes.size] do
    let .node x y d := nodes[i] | throw <| IO.userError "incorrect tag"
    let second := if i%2 == 0 then #[i, i+1] else #[i+2]
    unless x == #[i, i+1] && y == second && d == 0xffff_ffff_ffff_ffff - i.toUInt64 do
      throw <| IO.userError "incorrect fields"
