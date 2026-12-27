module

/-! Exercise native option workers, including a boxed zero, repeated use and recursion. -/

@[noinline] def choose (b : Bool) (x : @& α) : Option α :=
  if b then some x else none

@[noinline] def readValue (b : Bool) (x : @& α) (d : α) : α :=
  if let some y := choose b x then y else d

@[noinline] def findEven (n : Nat) : Option Nat :=
  match n with
  | 0 => none
  | n+1 => if n % 2 == 0 then some n else findEven n

@[noinline] def largest (n : Nat) : Nat :=
  if let some m := findEven n then m else 87

@[noinline] def sum (n s : Nat) : Nat :=
  match n with
  | 0 => s
  | k+1 => sum k (s + readValue (k % 2 == 0) k 1)

public def main : IO Unit := do
  let xs := #[1,2,3]
  let r := readValue true xs #[]
  assert! r.push 4 == #[1,2,3,4] && xs == #[1,2,3]
  assert! readValue false xs #[0] == #[0]
  assert! readValue true (none : Option Nat) (some 42) == none
  assert! readValue true 0 23 == 0
  assert! readValue true false true == false
  for v in ([none, some none, some (some none), some (some (some 0)),
      some (some (some 42))] : List (Option (Option (Option Nat)))) do
    let d := some (some (some 83))
    assert! readValue true v d == v
    assert! readValue false v d == d
    assert! (choose true v).isSome
    assert! (choose false v).isNone
  assert! (#[true, false].map (fun b => choose b xs)) == #[some xs, none]
  assert! largest 0 == 87 && largest 10 == 8 && largest 1 == 0
  assert! sum 1000 0 == 250000
