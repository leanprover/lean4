module

/-! Check exclusive pushes at capacity and ensure retained arrays preserve their contents. -/

@[noinline] def remember (a : @& Array Nat) := (a, a.size)

def fresh (n v : Nat) := (Array.emptyWithCapacity n).push v
def twice (a : Array Nat) (x y : Nat) := (a.push x).push y
def shared (a : Array Nat) (x y : Nat) :=
  let b := a.push x
  (b, b.push y)
def captured (a : Array Nat) (x y : Nat) :=
  let b := a.push x
  (remember b, b.push y)

@[noinline] def fill (a : Array Nat) (n : Nat) : Array Nat :=
  match n with
  | 0 => a
  | i+1 => fill ((a.push i).push n) i

public def main : IO Unit := do
  for cap in [0, 1, 10] do
    let x := 2^80 + cap
    let a := fresh cap x
    unless a == #[x] && twice a 1 2 == #[x, 1, 2] && a == #[x] do
      throw <| IO.userError "unexpected push"
    unless shared a 3 4 == (#[x, 3], #[x, 3, 4]) do
      throw <| IO.userError "mutated shared array"
    unless captured a 5 6 == ((#[x, 5], 2), #[x, 5, 6]) do
      throw <| IO.userError "mutated retained array"
    let b := fill a 100
    unless b.size == 201 && b[0]! == x && b[200]! == 1 && a == #[x] do
      throw <| IO.userError "incorrect growth"
