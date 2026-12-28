module
import Lean

/-! Check declaration projections after priming the shared and owned caches with module indices. -/

open Lean

run_meta do
  let a ← getConstInfo ``Nat.succ
  let b ← getConstInfo ``Nat.add
  let names := #[a.name, b.name]
  let t := ImportedConsts.mergeModuleTreesLazy #[(3, ConstTrie.ofArrays names #[a, b])]
  let u := ImportedConsts.mergeModuleTreesLazy #[(5, ConstTrie.ofArrays #[a.name] #[a])]
  let v := ImportedConsts.mergeModuleTreesLazy #[(8, ConstTrie.ofNames names)]
  for root in [v, ← v.withCache] do
    unless root.findExtraModIdxCached? a.name == some 8 && root.findExtraEntryCached? b.name == some ((), 8) do
      throwError "wrong extra declaration index"
  for root in [t, u, ← t.withCache, ← u.withCache, t] do
    for i in [:8] do
      for name in [a.name, b.name, `Missing, Name.anonymous] do
        let expected := root.findEntry? name
        unless root.findConstModIdxCached? name == expected.map Prod.snd do
          throwError "wrong module index"
        let n := if i % 2 == 0 then name else name.toString.toName
        if n == name then
          unless (root.findConstCached? n).map (·.name) == expected.map (·.1.name) &&
              (root.findConstEntryCached? n).map (·.1.name) == expected.map (·.1.name) do
            throwError "wrong cached declaration for {name}"

-- Prime by declaration and exercise indices on both sides of the small natural boundary.
run_meta do
  let a ← getConstInfo ``Nat.add
  let missing := `Missing
  for i in [0, 1, 2^31 - 1, 2^32 + 7, 2^63 - 1, 2^96] do
    let t := ImportedConsts.mergeModuleTreesLazy #[(i, ConstTrie.ofArrays #[a.name] #[a])]
    let u := ImportedConsts.mergeModuleTreesLazy #[(i, ConstTrie.ofNames #[a.name])]
    for root in [t, ← t.withCache] do
      unless (root.findConstCached? a.name).isSome do throwError "missing declaration"
      for _ in [:2] do
        unless root.findConstModIdxCached? a.name == some i &&
            (root.findConstModIdxCached? missing).isNone do throwError "wrong index {i}"
    for root in [u, ← u.withCache] do
      for _ in [:2] do
        unless root.findExtraModIdxCached? a.name == some i &&
            (root.findExtraModIdxCached? missing).isNone do throwError "wrong extra index {i}"
