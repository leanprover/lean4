module

/-! Exercise decoded two-argument jumps with repeated sources and mixed scalar and object slots. -/

@[noinline] private def combine (x y : String) (v : UInt64) := x ++ toString v ++ y

@[noinline] private def mixed (p : Bool) (x : String) (u : UInt64) :=
  let (s, v) := if p then (x ++ "a", u + 1) else ("b" ++ x, u - 1)
  combine s s (v + 3)

@[noinline] private def pair (p : Bool) (x y : String) (v : UInt64) :=
  let (a, b) := if p then (x, x) else (y, x)
  combine a b (v + 2)

public def main (args : List String) : IO Unit := do
  let s := toString args.length
  for i in [:256] do
    let k := i.toUInt64
    let p := i % 2 == 1
    let t := if p then s ++ "a" else "b" ++ s
    unless mixed p s k == combine t t ((if p then k + 1 else k - 1) + 3) do
      throw <| IO.userError "mixed arguments"
    unless pair p s "c" k == combine (if p then s else "c") s (k + 2) do
      throw <| IO.userError "repeated arguments"
