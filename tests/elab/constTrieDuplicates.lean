module
import Lean.ConstTrie

/-! Check duplicate detection and module order for wide constant tries with overlapping imports. -/

open Lean

private def trees : Array (Nat × ConstTrie Unit) := Id.run do
  let mut trees := #[]
  for i in [:4] do
    let mut names := (Array.range 512).map fun j => Name.num .anonymous (4 * j + i)
    if i < 3 then names := names.push `ns.common
    if i < 2 then names := names.push `pair
    if i == 0 || i == 3 then names := (names.push `other).push `other.child
    trees := trees.push (i, ConstTrie.ofNames names)
  return trees

private def duplicates (covered : Array UInt64) : Array (Name × Array Nat) :=
  (ImportedConsts.collectDuplicates trees covered).map fun d => (d.name, d.entries.map Prod.snd)

#guard (duplicates #[]).size == 4
#guard (duplicates #[0, 0, 0, 0]) == duplicates #[]
#guard (duplicates #[1, 1, 1, 1]).isEmpty
#guard (duplicates #[256, 256, 256, 256]).isEmpty

-- The first three modules share coverage pairwise, but no bit covers all three.
#guard (duplicates #[3, 5, 6, 8]).size == 3
#guard (duplicates #[3, 5, 6, 8]).contains (`ns.common, #[0, 1, 2])
#guard (duplicates #[3, 5, 6, 8]).contains (`other, #[0, 3])
#guard (duplicates #[3, 5, 6, 8]).contains (`other.child, #[0, 3])
#guard (duplicates #[255, 256, 0, 1]).contains (`pair, #[0, 1])
