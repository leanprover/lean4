module

/-! Test projection chains that cross case analysis. -/

public structure Frame where
  values : List (Nat × Nat)
  last : Nat

@[noinline] public def frame (n : Nat) : Frame :=
  ⟨if n == 0 then [] else [(n, n+1)], n⟩

public def readFrame (n : Nat) :=
  match (frame n).values with
  | [] => 0
  | p :: _ => p.2

@[noinline] public def maybe (n : Nat) : Option Nat × Nat :=
  (if n == 0 then none else some (n+1), n)

public def select (n : Nat) := (maybe n).1.getD n

@[noinline] public def head? (n : Nat) : Option (Option Nat) × Nat :=
  (if n == 0 then none else some (if n == 1 then none else some (n+1)), n)

public def selectHead (n : Nat) := (head? n).1.getD none

@[noinline] def pair (a : Array Nat) (b : Bool) : Option (Array Nat × Array Nat) × Array Nat :=
  (if b then some (a, a) else none, a)

@[noinline] def takeFirst (a : Array Nat) (b : Bool) :=
  match (pair a b).1 with
  | none => #[]
  | some p => p.1

public def main : IO Unit := do
  for i in [:100] do
    for n in [i, i + 2^100] do
      let a := #[n]
      let expected := if n == 0 then 0 else n+1
      unless readFrame n == expected && select n == expected &&
          selectHead n == (if n > 1 then some (n+1) else none) do
        throw <| IO.userError "wrong branch"
      unless (takeFirst a true).push i == #[n,i] && (takeFirst a false).isEmpty && a == #[n] do
        throw <| IO.userError "incorrect ownership"
