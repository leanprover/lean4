module

/-! Check array updates through nested joins and a borrowed call that retains an alias. -/

@[noinline] def update (xs : Array (Option Nat)) (i n : Nat) : Array (Option Nat) :=
  xs.modify i fun x =>
    match x with
    | none => some n
    | some k => if k == n then none else some (k + n)

@[noinline] def retain (xs : @& Array Nat) : Array Nat := xs

@[noinline] def sometimesShared (a : Array Nat) (b : Bool) (n : Nat) : Array Nat × Array Nat :=
  let xs := a.push n
  let ys := if b then retain xs else #[]
  (xs.push (n+1), ys)

public def main : IO Unit := do
  for i in [:128] do
    let n := 2^80 + i
    let xs := #[none, some n, some (n+1)]
    let ys := update xs 0 n
    let zs := update (update ys 1 n) 2 n
    unless xs == #[none, some n, some (n+1)] && ys == #[some n, some n, some (n+1)] &&
        zs == #[some n, none, some (2*n+1)] && update zs 3 n == zs do
      throw <| IO.userError "wrong value at join"
    for b in [true, false] do
      let (a, old) := sometimesShared #[i] b n
      unless a == #[i,n,n+1] && old == (if b then #[i,n] else #[]) do
        throw <| IO.userError "alias lost"
