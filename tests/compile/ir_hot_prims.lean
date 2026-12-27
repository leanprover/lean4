module

import Init

/-! Exercise decoded arithmetic, array updates and substring comparisons in hot interpreted code. -/

@[noinline] private def adjust (n : Nat) (bits : USize) : Nat :=
  ((n * 17).toUSize &&& bits).toNat

@[noinline] private def update (a : Array String) (i : USize) (s : String) :=
  if h : i.toNat < a.size then a.uset i s h else a

@[noinline] private def starts (s t : String) := s.startsWith t

public def main (args : List String) : IO Unit := do
  let t := "λ" ++ toString args.length
  let a := Array.replicate 32 t
  let mut b := a
  for j in [:128] do
    let n := if j % 2 == 0 then j else 2^100 + j
    unless adjust n 255 == (j * 17) % 256 do throw <| IO.userError "mask"
    let i := j % 32
    let s := t ++ toString j
    unless starts s t && !starts s (t ++ "x") do throw <| IO.userError "prefix"
    b := update b i.toUSize s
    if b[i]! != s || a[i]! != t then throw <| IO.userError "assignment"
