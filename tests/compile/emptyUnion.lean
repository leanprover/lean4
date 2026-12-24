module
import Std.Data.HashSet

/-! Test empty operands of hash map and hash set unions, including capacity and right bias. -/

open Std

private def check : Bool := Id.run do
  let small : HashMap Nat Nat := .emptyWithCapacity 1
  let large : HashMap Nat Nat := .emptyWithCapacity 2048
  let left := (small.insert 1 10).insert 2 20
  let right := (large.insert 2 30).insert 3 40
  for a in [small, large, left, right] do
    for b in [small, large, left, right] do
      let c := a ∪ b
      for k in [:5] do
        unless c[k]? == (b[k]? <|> a[k]?) do return false
      if a.isEmpty then
        unless c.inner.inner.buckets.size == b.inner.inner.buckets.size do return false
      else if b.isEmpty then
        unless c.inner.inner.buckets.size == a.inner.inner.buckets.size do return false
  let s : HashSet Nat := {1, 2}
  let empty := (s.erase 1).erase 2
  return (s ∪ empty) == s && (empty ∪ s) == s && (empty ∪ empty).isEmpty

public def main : IO Unit := do
  unless check do throw (IO.userError "hash table union")
