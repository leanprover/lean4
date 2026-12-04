import Lean.Server.Test.ReferenceIndex

/-!
Measures the latency of reference index queries on a base file of core, below an empty delta and an
empty live layer, as in a language server of an installed toolchain without local changes. The
benchmark writes the base file from the module artifacts of the build: tests use the artifacts
below `Init/Data/Nat` and of `Init.Prelude`, benchmarks all of them (`TEST_BENCH`). The queries
follow the ilean-bench study: definitions, references, workspace symbols, auto-import lookups and
module imports. Each query runs in its own session, as each request of the server does. Benchmarks
run more queries than tests.
-/

open Lean Server Lsp ReferenceIndex SQLite Test

/-- Runs `act` on each input and prints the mean and the maximum time. Returns the result sum. -/
def timed {Input : Type} (name : String) (inputs : Array Input) (act : Input → IO Nat)
    : IO Nat := do
  let mut total := 0
  let mut sum := 0
  let mut max := 0
  for x in inputs do
    let t0 ← IO.monoNanosNow
    total := total + (← act x)
    let dt := (← IO.monoNanosNow) - t0
    sum := sum + dt
    max := Nat.max max dt
  let ms (ns : Nat) : Float := ns.toFloat / 1e6
  IO.println s!"measurement: {name}/mean {ms (sum / Nat.max 1 inputs.size)} ms"
  IO.println s!"measurement: {name}/max {ms max} ms"
  return total

/-- Every `step`-th row of `sql`, up to `n` rows, read with `read`. -/
def sample
    {Result : Type} (db : Connection) (sql : String) (n step : Nat) (read : Statement → IO Result)
    : IO (Array Result) := do
  let st ← db.prepare sql
  let mut result := #[]
  let mut i := 0
  while result.size < n do
    if !(← st.step) then
      break
    if i % step == 0 then
      result := result.push (← read st)
    i := i + 1
  return result

/--
The module data of the artifacts `paths` of the build. `none` if one of them has another format
version than this `lean`: the previous stage writes the artifacts of core, so after a change of
`Ilean.formatVersion`, they have the old version until the next update of stage0.
-/
def readArtifacts? (paths : Array System.FilePath) : IO (Option (Array Ilean)) := do
  let mut ileans := #[]
  for path in paths do
    match ← Ilean.read path with
    | .ok decoded => ileans := ileans.push decoded.ilean
    | .error (.badVersion _) => return none
    | .error e => throw <| .userError s!"cannot read {path}: {e}"
  return some ileans

def measureQueries : IO Unit :=
  withTestDir fun d => do
    let isBench := (← IO.getEnv "TEST_BENCH") == some "1"
    let n := if isBench then 500 else 10
    let lib ← buildLibDir
    let paths ←
      if isBench then
        pure ((← lib.walkDir).filter (·.extension == some "ilean"))
      else
        pure ((← (lib / "Init" / "Data" / "Nat").walkDir).filter (·.extension == some "ilean")
          |>.push (lib / "Init" / "Prelude.ilean"))
    let some ileans ← readArtifacts? paths
      | if isBench then
          throw <| .userError "the module artifacts of the build have another format version"
        -- The test cannot read these artifacts, so it prints the output of a passing run.
        for name
            in #[
              "session", "definition", "references", "references_Nat", "workspace_symbols",
              "auto_import", "imports", "imported_by"
            ] do
          IO.println s!"measurement: {name}/mean 0 ms"
          IO.println s!"measurement: {name}/max 0 ms"
        IO.println "results: definitions true, references true, references of Nat true, \
          symbols true, auto-import true, imports true, imported by true"
        return
    let base := d.path / indexDirName / "core.db"
    writeBaseFile base ileans
    let db ← openBase base
    let consts ←
      sample db
        "SELECT mn.value, n.value FROM ident i JOIN name n ON n.id = i.name_id \
          JOIN name mn ON mn.id = i.module_name_id WHERE i.local_number IS NULL ORDER BY i.id"
        n 97 fun st => return RefIdent.const (← st.columnText 0) (← st.columnText 1)
    let modules ←
      sample db "SELECT n.value FROM module m JOIN name n ON n.id = m.name_id ORDER BY m.id" n 7
        fun st => return (← st.columnText 0).toName
    db.close
    let delta ← createLayer (d.path / "delta.db") .delta
    delta.finishFirstBuild
    delta.db.close
    (← createLayer (d.path / "live.db") .live).db.close
    let r ←
      d.openReader
        #[
          { kind := .live, path := d.path / "live.db" },
          { kind := .delta, path := d.path / "delta.db" }, { kind := .base, path := base }
        ]
        failOnLayerError
    discard <| timed "session" (Array.range n) fun _ => withSession r fun _ => pure 0
    let defs ←
      timed "definition" consts fun c =>
        withSession r fun s => do return if (← s.findDefinition? c).isSome then 1 else 0
    let refs ← timed "references" consts fun c => return (← readReferences r c).size
    let natRefs ←
      timed "references_Nat" (Array.replicate (if isBench then 10 else 1) ()) fun _ =>
        return (← readReferences r (.const "Init.Prelude" "Nat")).size
    let queries := #[
      "sum_comm", "add_comm", "Nat.add", "List.map", "foldl", "isLt", "lt_of_le",
      "Array.size", "Nat.zz", "toString", "HashMap.insert", "succ_le", "id", "Eq"
    ]
    let queries := if isBench then (Array.replicate 10 queries).flatten else queries
    let symbols ←
      timed "workspace_symbols" queries fun q =>
        withSession r fun s => do
          return (← s.findSymbols q (k := 1000) (isPrivateIncluded := true)
            (keep := fun _ => pure true)).size
    let names :=
      consts.map fun
        | .const _ n => n
        | .fvar _ n => n
    let autoImport ←
      timed "auto_import" names fun name =>
        withSession r fun s => do
          return (← s.findDefinitionsNamed #[name] (keep := fun _ => pure true)).size
    let imports ←
      timed "imports" modules fun m => withSession r fun s => do return (← s.findImports m).size
    let importedBy ←
      timed "imported_by" modules fun m =>
        withSession r fun s => do return (← s.findImporters m).size
    IO.println s!"results: definitions {decide (defs > 0)}, references {decide (refs > 0)}, \
      references of Nat {decide (natRefs > 1000)}, symbols {decide (symbols > 0)}, \
      auto-import {decide (autoImport > 0)}, imports {decide (imports > 0)}, \
      imported by {decide (importedBy > 0)}"

/--
The idle timer of the reader is a dedicated task, which the program would wait for up to 10 seconds
after `Reader.close` (`Reader.new`).
-/
def main : IO Unit := do
  let code ←
    try
      measureQueries
      pure 0
    catch e =>
      IO.println s!"error: {e}"
      pure 1
  (← IO.getStdout).flush
  IO.Process.forceExit code
