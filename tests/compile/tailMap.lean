module
import all Lean.Data.PersistentArray

/-! Map to a different type on either side of persistent array node boundaries. -/

open Lean

example (f : α → β) (t : PArray α) (h : t.root = .node #[]) :
    t.map f = { t with root := .node #[], tail := (t.tail.mapM (m := Id) (pure <| f ·)).run } := by
  simp [PersistentArray.map, PersistentArray.hasEmptyRoot, h]

example (f : α → β) (t : PArray α) (h : !t.hasEmptyRoot) :
    t.map f = (t.mapM (m := Id) (pure <| f ·)).run := by
  simp_all [PersistentArray.map, PersistentArray.mapM]

private def check (t : PArray Nat) : IO Unit := do
  let xs := Array.range t.size
  let ys := t.map toString
  unless ys.toArray == xs.map toString && ys.tailOff == t.tailOff &&
      ys.shift == t.shift && ys.size == t.size do
    throw (IO.userError "map changed layout or order")
  unless (ys.push "last").toArray == (xs.map toString).push "last" && t.toArray == xs do
    throw (IO.userError "shared update")

public def main : IO Unit := do
  for n in [0, 1, 2, 31, 32, 33, 63, 64, 1023, 1024, 1025, 1056, 1057] do
    let t := (List.range n).toPArray'
    check t
    check t.pop
  check { root := .node #[.leaf #[0, 1]], tail := #[2], size := 3 }
  check { root := .leaf #[0], tail := #[1], size := 2 }
