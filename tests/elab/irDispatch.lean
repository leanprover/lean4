module
import Init

/-! Alternate primitive calls, constructor layouts, projections and joins in one decoded loop. -/

@[noinline] def routeLoop (xs : Array Nat) (s : String) (n : Lean.Name) (seed : Nat) : Nat :=
  let rec go (x : Nat × Nat) (i : Nat) : Nat :=
    if h : i < xs.size then
      let a := xs[i]
      let y := if n == Lean.Name.mkSimple s then (x.1 + a, x.2 + 1) else (x.1 + 1, x.2 + a)
      go y (i + 1)
    else
      x.1 * 2 + x.2
  go (seed, 0) 0

#eval show IO Unit from do
  for k in [:128] do
    let xs := Array.range k
    let n := 2^80 + k
    let sum := k * (k - 1) / 2
    unless routeLoop xs "alpha" `alpha n == 2*(n + sum) + k &&
           routeLoop xs "beta" `gamma n == 2*(n + k) + sum do
      throw <| IO.userError "wrong interpreter instruction"
