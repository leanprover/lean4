import Lean.CoreM

/-!
The process caches lookups of imported constants. This test looks up names that are stored in the
`.olean` files of a temporary import, and then looks up equal names after these files are unmapped.
-/

open Lean

/-- The number of `names` that `env` contains. -/
def count (env : Environment) (names : Array Name) : Nat :=
  names.foldl (fun c n => if env.contains n then c + 1 else c) 0

/--
Looks up the names of some temporarily imported constants in `env`. The result contains copies of
these names.
-/
unsafe def lookupTemporary (env : Environment) (names : Array Name) : IO (Array String × Nat) :=
  withImportModules #[{ module := `Lean.Data.Lsp.Ipc }] {} fun tmp => do
    let found := names.filterMap fun n => (tmp.find? n).map (·.name)
    return (found.map fun n => String.ofList n.toString.toList, count env found)

/-- info: (4, 1, 1) -/
#guard_msgs in
#eval show CoreM (Nat × Nat × Nat) from unsafe do
  let env ← getEnv
  let (copies, before) ← lookupTemporary env
    #[`Lean.Lsp.Ipc.IpcM, `Lean.Lsp.Ipc.ipcStdioConfig, `Lean.Lsp.Ipc.writeRequest, `Lean.Name]
  return (copies.size, before, count env (copies.map String.toName))

/-!
A temporary environment has a cache of its own. Here, the looked-up names belong to a second
temporary import that is unmapped first. The names with numbers are not in the environment.
-/

/-- info: (4, 1, 1, 0, 0) -/
#guard_msgs in
#eval show CoreM (Nat × Nat × Nat × Nat × Nat) from unsafe do
  withImportModules #[{ module := `Init.Prelude }, { module := `Lean.Data.Name }] {} fun env => do
    let (copies, before) ← lookupTemporary env
      #[`Lean.Lsp.Ipc.IpcM, `Lean.Lsp.Ipc.ipcStdioConfig, `Lean.Lsp.Ipc.writeRequest, `Lean.Name]
    let numbered (i : Nat) := #[Name.num `Lean.Name i, .str (.num `Lean.Name (2 ^ 70 + i)) "a"]
    return (copies.size, before, count env (copies.map String.toName), count env (numbered 1),
      count env (numbered 1))
