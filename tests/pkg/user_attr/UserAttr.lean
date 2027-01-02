import UserAttr.Tst
import UserAttr.MetaUser
import UserAttr.Grind13725

open Lean

def tst : MetaM Unit := do
  let env ← getEnv
  assert! (blaAttr.hasTag env `f)
  assert! (blaAttr.hasTag env `g)
  assert! !(blaAttr.hasTag env `id)
  pure ()

#eval tst

/-!
The imported entries of all extensions, including those of `bla` and `foo` registered by imported
initializers, equal the entries stored in the imported modules' data.
-/
unsafe def checkEntries : CoreM Unit := do
  let env ← getEnv
  let mods := env.header.moduleData
  let mut found := 0
  for ext in ← persistentEnvExtensionsRef.get do
    let s := ext.toEnvExtension.getState (asyncMode := .sync) env
    unless s.importedEntries.size == mods.size do
      throwError "{ext.name}: {s.importedEntries.size} module entries, expected {mods.size}"
    for h : i in [0:mods.size] do
      let exp := (mods[i].entries.find? (·.1 == ext.name)).map (·.2) |>.getD #[]
      let act := ext.getModuleEntries env i
      unless act.size == exp.size && s.importedEntries[i]!.size == exp.size &&
          (exp.isEmpty || ptrEq act exp && ptrEq act s.importedEntries[i]!) do
        throwError "{ext.name}: wrong entries for module {env.header.moduleNames[i]!}"
      if ext.name == `blaAttr || ext.name == `fooAttr then
        found := found + exp.size
  -- `f`, `g` tagged `bla` and `h1`, `h2` tagged `foo` in `UserAttr.Tst`
  unless found == 4 do
    throwError "found {found} entries of the user attributes"

#eval unsafe checkEntries
