import Lean

/-!
The imported entries of every persistent environment extension, as seen through `importedEntries`,
`getModuleEntries` (also at the server level) and `getModuleIREntries`, equal the entries stored in
the imported modules' data, including for an import of no modules.
-/

open Lean

def entriesOf (d : ModuleData) (ext : Name) : Array EnvExtensionEntry :=
  (d.entries.find? (·.1 == ext)).map (·.2) |>.getD #[]

unsafe def sameEntries (a b : Array EnvExtensionEntry) : Bool :=
  a.size == b.size && (a.isEmpty || ptrEq a b)

/-- Checks all extensions against `env.header.moduleData`, comparing entry arrays by identity. -/
unsafe def checkMain (env : Environment) : IO Unit := do
  let mods := env.header.moduleData
  for ext in ← persistentEnvExtensionsRef.get do
    let s := ext.toEnvExtension.getState (asyncMode := .sync) env
    unless s.importedEntries.size == mods.size do
      throw <| .userError s!"{ext.name}: {s.importedEntries.size} module entries, expected {mods.size}"
    for h : i in [0:mods.size] do
      let exp := entriesOf mods[i] ext.name
      unless sameEntries s.importedEntries[i]! exp && sameEntries (ext.getModuleEntries env i) exp do
        throw <| .userError s!"{ext.name}: wrong entries for module {env.header.moduleNames[i]!}"

/-- Reads the given parts of each module's files afresh, so entries can only be compared by size. -/
def readParts (env : Environment) (exts : Array String) : IO (Array ModuleData) := do
  env.header.moduleNames.mapM fun mod => do
    let olean ← findOLean mod
    let fnames := exts.map fun e => olean.withExtension e
    let parts ← readModuleDataParts fnames
    let some (d, _) := parts.back? | throw <| .userError s!"no parts for {mod}"
    return d

/--
Checks the server-level entries of a module-system import made at `.server` level. Modules imported
with `import all` and modules of which only the IR is loaded use their main data at all levels.
-/
def checkServer (env : Environment) : IO Unit := do
  let server ← readParts env #["olean", "olean.server"]
  let mods := server.mapIdx fun i d =>
    let imp := env.header.modules[i]!
    if imp.importAll || !imp.hasData then env.header.moduleData[i]! else d
  if mods.size == (mods.filter (·.entries.isEmpty)).size then
    throw <| .userError "no server entries found"
  for ext in ← persistentEnvExtensionsRef.get do
    for h : i in [0:mods.size] do
      let exp := entriesOf mods[i] ext.name
      unless (ext.getModuleEntries (level := .server) env i).size == exp.size do
        throw <| .userError s!"{ext.name}: wrong server entries for module {env.header.moduleNames[i]!}"

/-- Checks `getModuleIREntries` against the `.ir` files of module-system imports. -/
def checkIR (env : Environment) : IO Unit := do
  let mods ← readParts env #["ir.sig", "ir"]
  let mut nonEmpty := 0
  for ext in ← persistentEnvExtensionsRef.get do
    for h : i in [0:mods.size] do
      let exp := entriesOf mods[i] ext.name
      unless (ext.getModuleIREntries env i).size == exp.size do
        throw <| .userError s!"{ext.name}: wrong IR entries for module {env.header.moduleNames[i]!}"
      nonEmpty := nonEmpty + (if exp.isEmpty then 0 else 1)
  if nonEmpty == 0 then
    throw <| .userError "no IR entries found"

-- The environment of this file, after running all `addImportedFn`s.
#eval show CoreM Unit from do
  unsafe checkMain (← getEnv)

/-- info: ok -/
#guard_msgs in
#eval show IO Unit from do
  -- Without running `addImportedFn`s.
  let env ← importModules #[`Lean.Environment] {} (loadExts := false)
  unsafe checkMain env
  checkIR env
  -- Server level: server entries differ from the main ones.
  let env ← importModules #[`Lean.Environment] {} (level := .server) (loadExts := false)
  unsafe checkMain env
  checkServer env
  -- No imports at all.
  let env ← importModules #[] {} (loadExts := false)
  unless env.header.moduleData.isEmpty do throw <| .userError "expected no modules"
  unsafe checkMain env
  IO.println "ok"
