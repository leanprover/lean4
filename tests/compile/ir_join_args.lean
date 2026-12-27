module

/-! Exercise hot joins with several boxed and unboxed arguments and nested branch targets. -/

@[noinline] private def rearrange (x y z : String) (n : Nat) (u v : UInt64) : String × UInt64 :=
  let (a, b, c, i, j) :=
    match n % 3 with
    | 0 => (x, y, z, u, v)
    | 1 => (z, x, y, v, u)
    | _ => (y, z, x, v, v)
  let t := if n % 2 == 0 then (a, b, i) else (b, a, j)
  (t.1 ++ t.2.1 ++ c, t.2.2 + 1)

public def main (args : List String) : IO Unit := do
  let s := toString args.length
  for n in [:512] do
    let r := rearrange s "y" "z" n 20 30
    let (x, y, z) := if n % 3 == 0 then (s, "y", "z") else
      if n % 3 == 1 then ("z", s, "y") else ("y", "z", s)
    let expected := if n % 2 == 0 then x ++ y ++ z else y ++ x ++ z
    let v := if n % 6 == 0 || n % 6 == 1 then 21 else 31
    unless r == (expected, v) do throw <| IO.userError "incorrect join arguments"
