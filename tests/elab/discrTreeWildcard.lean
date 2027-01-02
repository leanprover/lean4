module

import Lean

/-! Check skipped reductions and the order of wildcard, exact, and prefix matches. -/

open Lean Meta DiscrTree

opaque f : Nat → Nat → Nat
abbrev probe := Nat.zero

run_meta do
  let x := mkConst ``probe
  let leaf : Trie Nat := .node #[1] #[]
  let trees : Array (Trie Nat) := #[
    .chain .star leaf,
    .node #[] #[(.star, leaf)],
    .lazy (Thunk.mk fun _ => .chain .star leaf),
    .suffix #[.star] 0 1]
  withOptions (diagnostics.set · true) do
    let before := (← get).diag.unfoldCounter.findD ``probe 0
    let empty : DiscrTree Nat := {}
    let d := empty.insertKeyValue #[.const ``f 0] 1
    let pruned := d.mapArrays fun _ => (#[] : Array Nat)
    for t in [empty, pruned] do
      guard (← t.getMatch x).isEmpty
      guard (← t.getMatchWithExtra x).isEmpty
    for t in trees do
      let d : DiscrTree Nat := { root := empty.root.insert (.const ``f 1) t }
      guard ((← d.getMatch (mkApp (mkConst ``f) x)) == #[1])
    let n := (← get).diag.unfoldCounter.findD ``probe 0 - before
    unless n == 0 do throwError "unfolded probe {n} times during matching"

run_meta do
  let cs : Array (Key × Trie Nat) := #[(.star, .node #[1] #[]), (.other, .node #[2] #[])]
  for t in [Trie.node #[] cs, .wide #[] ⟨cs, {}⟩, .lazy (Thunk.mk fun _ => .node #[] cs)] do
    let lookup (k : Key) := Id.run <|
      t.getMatchLoop (fun _ => pure (k, ())) (fun todo _ => todo) #[mkConst ``probe] #[0]
    guard (lookup .other == #[0, 1, 2])
    guard (lookup .star == #[0, 1])
    guard (lookup .arrow == #[0, 1])

run_meta do
  let mut d : DiscrTree Nat := {}
  d := d.insertKeyValue #[.const ``f 0] 1
  d := d.insertKeyValue #[.const ``f 1, .star] 2
  d := d.insertKeyValue #[.const ``f 2, .star, .star] 3
  let e := mkApp2 (mkConst ``f) (mkConst ``probe) (mkConst ``probe)
  guard ((← d.getMatchWithExtra e) == #[(3, 0), (2, 1), (1, 2)])
