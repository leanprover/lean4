module
import Lean.Data.PersistentHashMap

/-!
Check lookups in collision nodes, including the stored key returned for an equal query
and searches starting at a nonzero index.
-/

open Lean PersistentHashMap

private structure Key where
  id : Nat
  tag : Nat

private instance : Hashable Key := ⟨fun _ => 0⟩
private instance : BEq Key := ⟨fun a b => a.id == b.id⟩

private def check (m : PersistentHashMap Key Nat) (id : Nat) (tag? : Option Nat) : IO Unit := do
  let k : Key := ⟨id, 100⟩
  unless m.contains k == tag?.isSome && m.find? k == tag?.map (· + 1) &&
      (m.findEntry? k).map (fun (k, v) => (k.tag, v)) == tag?.map (fun t => (t, t + 1)) &&
      (m.findKeyD k k).tag == tag?.getD 100 do
    throw <| IO.userError s!"unexpected lookup for {id}"

public def main : IO Unit := do
  let mut m : PersistentHashMap Key Nat := {}
  for i in 0...16 do
    m := m.insert ⟨i, i⟩ (i + 1)
    for j in 0...=i do check m j (some j)
    check m (i + 1) none
  let m' := (m.insert ⟨3, 33⟩ 34).erase ⟨7, 0⟩
  check m' 3 (some 33)
  check m' 7 none
  check m 3 (some 3)
  check m 7 (some 7)
  let keys := #[11, 22, 33]
  let vals := #[1, 2, 3]
  for i in #[0, 1, 2, 3, 2^65] do
    let hit := decide (i ≤ 1)
    unless findAtAux keys vals rfl i 22 == (if hit then some 2 else none) &&
        findEntryAtAux keys vals rfl i 22 == (if hit then some (22, 2) else none) &&
        findKeyDAtAux keys vals rfl i 22 0 == (if hit then 22 else 0) &&
        containsAtAux keys vals rfl i 22 == hit do
      throw <| IO.userError s!"unexpected result from index {i}"
