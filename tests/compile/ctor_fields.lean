module

/-! Test direct initialization of one-field and two-field constructors with shared payloads. -/

inductive Box where
  | left (a : Array Nat)
  | right (a : Array Nat)

@[noinline] private def wrap (p : Bool) (a : Array Nat) : Box :=
  if p then .left a else .right a

@[noinline] private def both (a b : Array Nat) := (a, b)
@[noinline] private def prepend (a : Array Nat) (as : List (Array Nat)) := a :: as

public def main : IO Unit := do
  let mut stack := []
  for n in [:4096] do
    let a := #[n]
    let b := if n % 2 == 0 then a else #[n + 1]
    let (x, y) := both a b
    let z := match wrap (n % 2 == 0) y with
      | .left t => t.push 1
      | .right t => t.push 2
    if x != #[n] || y != b || z != b.push (1 + n % 2) then
      throw <| IO.userError "constructor field mismatch"
    stack := prepend x stack
  unless stack.map (·[0]!) == (List.range 4096).reverse do
    throw <| IO.userError "corrupted list"
