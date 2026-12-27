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

-- A hash collision after several matching children must preserve the earlier entries.
-- Later children can still belong to any of the groups, including the first.
private def checkCollisions : Bool :=
  let a := Name.num `p 17
  let b := Name.num `p (2^64)
  let c := Name.num `p (2^64 + 1)
  let names := #[a, a, b, c, b, a]
  let trees := names.mapIdx fun i n => (i, ConstTrie.ofNames #[n])
  let dups := (ImportedConsts.collectDuplicates trees).map fun d => (d.name, d.entries.map Prod.snd)
  let merged := ImportedConsts.mergeModuleTreesLazy trees (·.back?)
  dups == #[(a, #[0, 1, 5]), (b, #[2, 4])] &&
    names.map (fun n => (merged.findEntry? n).map Prod.snd) ==
      #[some 5, some 5, some 4, some 3, some 4, some 5]

#guard checkCollisions
