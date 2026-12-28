module
import Lean.ConstTrie

/-! Check hash and module order when duplicate detection sorts many children at once. -/

open Lean

private def checkOrder (n : Nat) (indices : Array Nat) : Bool := Id.run do
  let names := (Array.range n).map fun i => Name.num .anonymous (i * 101)
  let trees := indices.map fun i => (i, ConstTrie.ofNames names)
  let expected := indices.qsort (· < ·)
  let dups := ImportedConsts.collectDuplicates trees
  unless dups.size == n do return false
  let mut last : UInt64 := 0
  for d in dups do
    if d.name.hash < last || d.entries.map Prod.snd != expected then return false
    last := d.name.hash
  return true

#guard checkOrder 0 #[0, 1]
#guard checkOrder 1 #[0, 1]
#guard checkOrder 256 #[1, 2, 5]
#guard checkOrder 4096 #[0, 1, 2, 3]
#guard checkOrder 1024 #[3, 2, 1, 0]
#guard checkOrder 512 #[0, 0, 1]
#guard checkOrder 512 #[1, 2^80, 2^81]
