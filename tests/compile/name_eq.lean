module

/-! Exercise name equality on shared and distinct prefixes, including the shared hash
used for numeric components outside the UInt64 range. -/

open Lean

@[noinline] def check (x y : Name) (expected : Bool) : IO Unit := do
  unless (x == y) == expected && (y == x) == expected do
    throw <| IO.userError s!"unexpected equality result for {x} and {y}"

@[noinline] def buildPrefix (n : Nat) : Name :=
  (List.range n).foldl (fun p i => .str (.num p i) (toString i ++ "α\x00b")) .anonymous

public def main : IO Unit := do
  for n in [0, 1, 2, 12, 256] do
    let a := buildPrefix n
    let b := buildPrefix n
    check a a true
    check a b true
    check a .anonymous (n == 0)
    check (.str a "") (.num b 0) false
    check (.str a "x") (.str b "y") false
    let xs := [0, 1, 17, 2^64 - 1, 2^64, 2^64 + 1, 2^128]
    for i in xs do
      for j in xs do
        check (.num a i) (.num b j) (i == j)
        check (.str (.num a i) "end") (.str (.num b j) "end") (i == j)
  for n in [15, 16, 17, 18, 31, 32, 33, 64] do
    let bytes := List.replicate (n - 2) 'a' ++ ['\x00', 'b']
    let a := String.ofList bytes
    let b := bytes.foldl String.push ""
    let x := Name.str (buildPrefix 4) a
    check x (.str (buildPrefix 4) b) true
    for i in [:n] do
      check x (.str (buildPrefix 4) (String.ofList (bytes.set i 'c'))) false
    check (.num x (2^128)) (.num (.str (buildPrefix 4) b) (2^128)) true
