module

import Init

/-! Exercise hot interpreted calls with erased slots, repeated arguments and mixed register types. -/

@[noinline] private def pack {α : Type} (x : α) (i : UInt64) (j : Nat) (y : α) (d : Float) :
    α × α × UInt64 × Float :=
  (y, x, i + j.toUInt64, d + 1)

@[noinline] private def bounce (n : Nat) (x y : String) (a : UInt64) (b : Float) :
    String × String × UInt64 × Float :=
  match n with
  | 0 => pack x a 0 x b
  | k+1 =>
    let (s, t, c, d) := pack x a (k+1) y b
    let r := bounce k s t c d
    if k == 0 then r else (r.1, r.2.1, r.2.2.1, r.2.2.2)

public def main (args : List String) : IO Unit := do
  for i in [1, 3, 6, 257, 16, 513] do
    let x := "x" ++ toString args.length
    let y := "y" ++ toString args.length
    let z := if i % 2 == 0 then x else y
    let expected := (z, z, (3 + i * (i + 1) / 2).toUInt64, (i + 1).toUInt64.toFloat)
    unless bounce i x y 3 0 == expected do
      throw <| IO.userError "corrupted call arguments"
