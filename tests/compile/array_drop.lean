module

import Init

/-! Check array copies and drops on small, full and partial groups of mixed elements. -/

@[noinline] private def mkArr (n : Nat) : Array (Option (Array Nat)) := Id.run do
  let mut r := #[]
  for i in [:n] do r := r.push (if i % 3 == 0 then none else some #[i, n])
  return r

@[noinline] private def replaceEntry (r : Array (Option (Array Nat))) (j : Nat) :=
  if h : j < r.size then r.set j (some #[j]) else r

public def main : IO Unit := do
  for n in [0, 1, 2, 3, 4, 5, 8, 15, 16, 17, 31, 32, 33, 48, 64, 256] do
    let a := mkArr n
    for j in [:n+1] do
      let b := replaceEntry a j
      if a.size != n || b.size != n then throw <| IO.userError "size"
      for i in [:n] do
        let x := if i % 3 == 0 then none else some #[i, n]
        let y := if i == j then some #[i] else x
        unless a[i]! == x && b[i]! == y do throw <| IO.userError "bad element"
