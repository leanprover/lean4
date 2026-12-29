module
import Lean.Data.NameMap.Basic
meta import Lean.Data.NameMap.Basic

/-! Test the order and membership of name set unions, including different names with equal hashes. -/

open Lean

private def check (s t : NameSet) : IO Unit := do
  let expected := (Std.TreeSet.merge s t).toList
  unless Std.TreeSet.toList (s ++ t) == expected && Std.TreeSet.toList (s ∪ t) == expected do
    throw (IO.userError "name set union changed the ordered keys")

#eval show IO Unit from do
  let collisions : Array Name := #[.num `p 17, .num `p (2^64), .num `p (2^64 + 1)]
  let pool := collisions ++ #[.anonymous, `p, `p.q, `q, `α, `«p.q»] ++
    (Array.range 256).map fun i => Name.num `p i
  for n in [0, 1, 2, 3, 16, 50, 128, pool.size] do
    let a := NameSet.ofArray (pool.extract 0 n)
    let b := NameSet.ofArray (pool.extract (n/2) pool.size)
    check a a
    check a b
    check b a
    check (a ++ b) b
