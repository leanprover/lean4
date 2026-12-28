module

/-! Check wildcard matches over both immediate values and shared heap objects. -/

inductive Payload where
  | data (xs : Array Nat)
  | empty

@[noinline] def takeData (x : Payload) : Array Nat :=
  if let .data xs := x then xs else #[]

@[noinline] def replace (x : Payload) : Payload :=
  match x with
  | .empty => .data #[17]
  | _ => .empty

@[noinline] def get (o : Option Nat) : Nat :=
  match o with
  | some n => n
  | _ => 5

inductive Mixed where
  | zero
  | one (n : Nat)
  | two
  | three (a b : Nat)

@[noinline] def isTwo (x : Mixed) : Bool :=
  match x with
  | .two => true
  | _ => false

public def main : IO Unit := do
  let n := 2^150
  let x := Payload.data #[n]
  let ys := (takeData x).push 3
  unless ys == #[n, 3] && takeData x == #[n] && get (some n) == n && get none == 5 do
    throw <| IO.userError "invalid payload"
  unless takeData (replace x) == #[] && takeData (replace .empty) == #[17] do
    throw <| IO.userError "invalid wildcard"
  unless isTwo .two && !isTwo .zero && !isTwo (.one n) && !isTwo (.three n n) do
    throw <| IO.userError "incorrect scalar match"
