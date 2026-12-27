module

/-! Check decoded projections from several objects, including dependent and single projections. -/

private structure Bundle where
  left : String × String × String
  mid : Nat × Nat
  right : String × String

@[noinline] private def combine (a b : Bundle) (swap : Bool) : String × Nat :=
  let (s, t, u) := a.left
  let (x, y) := b.right
  let (i, j) := a.mid
  if swap then (y ++ u ++ t ++ x ++ s, i + j) else (s ++ t ++ x ++ u ++ y, b.mid.2)

public def main (args : List String) : IO Unit := do
  let s := toString args.length
  for n in [:256] do
    let a := Bundle.mk (s, "t", "u") (n, n+1) ("a", "b")
    let b := Bundle.mk ("p", "q", "r") (n+2, n+3) ("x", "y")
    let r := combine a b (n % 2 == 0)
    let expected := if n % 2 == 0 then ("yutx" ++ s, 2*n+1) else (s ++ "txuy", n+3)
    unless r == expected do throw <| IO.userError "incorrect projection"
