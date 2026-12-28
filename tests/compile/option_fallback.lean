module

/-! Exercise nested, shared, exclusive and recursive results of nullable workers. -/

@[noinline] def fallback (n : Nat) (x : α) (other : Option α) : Option α :=
  if n == 0 then other else if n == 1 then none else some x

@[noinline] def pick (n : Nat) (x : α) (other : Option α) (d : α) : α :=
  if let some a := fallback n x other then a else d

@[noinline] def again (n : Nat) (x : α) (other : Option α) : Option α :=
  match n with
  | 0 => other
  | k+1 => if k == 0 then some x else again k x other

@[noinline] def pickAgain (n : Nat) (x : α) (other : Option α) (d : α) : α :=
  if let some a := again n x other then a else d

public def main : IO Unit := do
  for i in [:100] do
    let a := #[i, 2^100+i]
    let d := #[i, i]
    let b := some a
    unless pick 0 #[] b d == a && pick 1 #[] b d == d && pick 2 #[] b d == #[] &&
        pick 0 a (some #[i]) d == #[i] && pick 0 a none d == d &&
        pickAgain 0 d b #[] == a && pickAgain i.succ d b #[] == d && b == some a do
      throw <| IO.userError "lost or changed a shared value"
    for x in [none, some none, some (some 0), some (some i)] do
      let z := some (some (i + 10))
      unless pick 0 z (some x) z == x && pick 2 x none z == x &&
          pick 1 x (some x) z == z && pickAgain 0 z (some x) z == x do
        throw <| IO.userError "confused nested options"
