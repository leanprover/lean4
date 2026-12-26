module
meta import all Lean.Meta.SynthInstance

/-! Check the order and first observation of each class when merging type class dependencies. -/

open Lean

meta section

private def names (start size : Nat) : Array Name :=
  (Array.range size).map fun i => .num `C (start + i)

private def deps (ns : Array Name) (label : Name) : RecordedDeps :=
  { localInstClasses := ns
    instClassChanges := ns.map fun n => (n, [.erase label]) }

private def checkMerge (p c : RecordedDeps) : IO Unit := do
  let merged := c.mergeInto p
  let classes := c.localInstClasses.foldl (init := p.localInstClasses) fun a n =>
    if a.contains n then a else a.push n
  let changes := c.instClassChanges.foldl (init := p.instClassChanges) fun a e =>
    if a.any (·.1 == e.1) then a else a.push e
  unless merged.localInstClasses == classes && merged.instClassChanges == changes do
    throw <| IO.userError "unexpected class dependencies after merge"

#eval show IO Unit from do
  for n in [0, 1, 8, 31, 64, 257] do
    let p := deps (names 0 n) `first
    for m in [0, 1, 15, 16, 17, 64, 258] do
      let xs := names (n / 2) m
      let c := deps xs `second
      checkMerge p c
      checkMerge p { c with localInstClasses := xs.reverse }
      checkMerge { p with localInstClasses := #[] } c
      checkMerge p { c with instClassChanges := #[] }
      checkMerge p (deps (xs ++ xs.reverse) `second)
  let a := Name.num `C 7
  let b := Name.num `C (2^64 + 7)
  checkMerge (deps (names 0 128) `first) (deps (#[a, b, b] ++ names 0 128) `second)
