module

/-! Keep selected fields alive across calls and ownership changes at a join. -/

structure PairOfRows where
  xs : Array Nat
  ys : Array Nat

@[noinline] def rows (n : Nat) : PairOfRows := ⟨#[n, n+1], #[n+2]⟩
@[noinline] def readRow (a : @& Array Nat) := a[0]!
@[noinline] def chooseRow (n : Nat) (first mutate : Bool) :=
  let r := rows n
  let a := if first then r.xs else r.ys
  let h := readRow a
  if mutate then
    (h, a.push n, r)
  else
    (h, a, rows h)

@[noinline] def replaceRow (n : Nat) (first : Bool) :=
  let r := rows n
  let a := if first then r.xs else r.ys
  let r := { r with xs := r.xs.push n }
  (a, r)

public def main : IO Unit := do
  for n in [3, 2^90] do
    for b in [true, false] do
      let r := rows n
      let a := if b then r.xs else r.ys
      for update in [true, false] do
        let (h, v, t) := chooseRow n b update
        let expected := if update then r else rows h
        unless h == a[0]! && v == (if update then a.push n else a) &&
            t.xs == expected.xs && t.ys == expected.ys do
          throw <| IO.userError "row alias"
      let (old, new) := replaceRow n b
      unless old == a && new.xs == r.xs.push n && new.ys == r.ys do
        throw <| IO.userError "row replacement"
