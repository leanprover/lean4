module

import Lean

/-! Check that empty module slots and the order of foreign simp lemmas survive summary import. -/

open Lean Meta

example (consts : ImportedConsts ConstantInfo)
    (mods : Array (Option SimpModuleSummary × Array (ScopedEnvExtension.Entry SimpEntry))) :
    ImportedDeclKeyedMap.ofModules' consts
      (mods.map fun (idx?, _) => idx?.map (·.owned) |>.getD #[])
      (mods.filterMap (·.1)) (·.foreign) =
    ImportedDeclKeyedMap.ofModules consts
      (mods.map fun (idx?, _) => (idx?.map (·.owned) |>.getD #[], #[]))
      ((mods.filterMap (·.1)).map (·.foreign, #[])) := by
  rw [ImportedDeclKeyedMap.ofModules'_eq_ofModules, Array.map_map]
  rfl

private def summary (i : Nat) : Option SimpModuleSummary :=
  if i % 6 == 0 then
    some { (default : SimpModuleSummary) with
      owned := #[.decl (.num `localLemma i)]
      foreign := #[.decl `foreignLemma, .decl (.num `other (i % 5)), .decl `foreignLemma false true] }
  else none

#eval show CoreM Unit from do
  for n in [0, 1, 2, 31, 32, 65, 4096] do
    let summaries := (Array.range n).map summary
    let entries := summaries.map (·, #[])
    let env ← getEnv
    let result ← SimpModuleSummary.addImported {} entries { env, opts := {} }
    let expected : ImportedDeclKeyedMap Origin Unit := ImportedDeclKeyedMap.ofModules
      env.toKernelEnv.constants.map₁
      (summaries.map fun s => (s.map (·.owned) |>.getD #[], #[]))
      ((summaries.filterMap id).map ((·.foreign, #[])))
    let actual := result.lemmaNames.imported
    unless actual.ownedKeys == expected.ownedKeys && actual.ownedVals == expected.ownedVals &&
        actual.foreign.toList == expected.foreign.toList do
      throwError "mismatch importing {n} module summaries"
