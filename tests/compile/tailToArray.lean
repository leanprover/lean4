module
import Lean.Data.PersistentArray

/-! Check the representation and order of converted persistent arrays across tree boundaries. -/

open Lean

example (xs : Array α) : xs.foldl Array.push #[] = xs := by
  simpa using Array.foldl_push_eq_append (as := xs) (bs := #[]) (f := id) rfl

private unsafe def check (t : PArray Nat) : IO Unit := do
  let a := t.toArray
  unless a == Array.range t.size do throw (IO.userError "wrong order")
  if t.tailOff == 0 && !ptrEq a t.tail then
    throw (IO.userError "copied a tail-only array")
  unless a.push t.size == (t.push t.size).toArray && t.toArray == a do
    throw (IO.userError "shared update")

public unsafe def main : IO Unit := do
  for n in [1, 0, 2, 31, 32, 33, 63, 64, 1023, 1024, 1025, 1056, 1057] do
    let t := (List.range n).toPArray'
    check t
    check t.pop
  let t : PArray Nat := { root := .node #[.leaf #[0, 1]], tail := #[2], size := 3 }
  unless t.toArray == #[0, 1, 2] do throw (IO.userError "ignored the root")
