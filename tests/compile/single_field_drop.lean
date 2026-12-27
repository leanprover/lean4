module

/-! Transfer an owned field from fresh, aliased and persistent constructor results. -/

abbrev Result := Except String (Array Nat)

@[noinline] def choose (b : Bool) (xs : Array Nat) : Result :=
  if b then .ok xs else .error "missing"

@[noinline] def project (b : Bool) (xs : Array Nat) : Array Nat :=
  match choose b xs with
  | .ok ys => ys
  | .error _ => #[]

@[noinline] def copy (x : Result) : Result := x

@[noinline] def shared (x : Result) : Array Nat :=
  match copy x with
  | .ok ys => ys.push 9
  | .error _ => #[]

def fixed : Result := .ok #[42]

public def main : IO Unit := do
  for n in [1, 2^98] do
    let xs := #[n, n + 1]
    unless project true xs == xs && project false xs == #[] do
      throw <| IO.userError "unexpected projection"
    let r := choose true xs
    let ys := shared r
    unless ys == #[n, n + 1, 9] && r.toOption == some xs do
      throw <| IO.userError "changed shared result"
    unless shared fixed == #[42, 9] && fixed.toOption == some #[42] do
      throw <| IO.userError "changed persistent result"
