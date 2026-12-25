import Lean.Server.Test.ReferenceIndex

/-!
Tests the maintainer of the delta against a model, with random sequences of operations on three
library directories: artifacts and base files that appear, change and disappear, with and without
file-watcher events, restarts with another search path, and write transactions that fail. After
each sequence, one full scan must give the index that the search path defines: for each module, the
data of the artifact in the first directory that has one, or else that of the first base file that
holds the module. The delta must then hold exactly the modules with an artifact whose content the
base files do not give to readers. Half of the sequences have an event for each change. They must
reach this state without the full scan, also after transactions that fail.
-/

open Lean Server Lsp ReferenceIndex SQLite Test System

def moduleNames : Array Name := #[`A, `B, `C, `D]

/--
The model of one library directory: the definition lines of its artifacts and of its base file.
-/
structure DirModel where
  artifacts : Std.TreeMap Name Nat Name.quickCmp := {}
  base? : Option (Std.TreeMap Name Nat Name.quickCmp) := none
deriving Inhabited

/-- The files of a run, their model, and the maintainer that indexes them. -/
structure World where
  d : TestDir
  workspace : FilePath
  dirs : Array FilePath
  model : Array DirModel
  /-- The indices of the directories on the search path, in order. -/
  searchPath : Array Nat
  maintainer : TestMaintainer
  /-- Counts down to the write transaction that fails. -/
  failAt : IO.Ref (Option Nat)
  removalDelayMs : Nat
  /-- Whether each change of a file has a file-watcher event. Otherwise, two of three have one. -/
  hasAllEvents : Bool
  /-- The operations so far, for the report of a failure. -/
  ops : Array String := #[]

/--
The line that the index must give for `module`: that of the first artifact on the search path, or
without an artifact that of the first base file that holds the module.
-/
def World.expectedLine? (w : World) (module : Name) : Option Nat :=
  (w.searchPath.findSome? fun dirIndex => w.model[dirIndex]!.artifacts[module]?)
    <|> (w.searchPath.findSome? fun dirIndex => w.model[dirIndex]!.base?.bind (·[module]?))

/--
The row that the delta must have for `module`, as `readDeltaModules` prints it. Readers take a
module that the delta does not hold from the first base file on the search path that holds it. So
the delta holds a module with an artifact unless that base file is the one of the directory of the
artifact and has the same content. It holds no module without an artifact.
-/
def World.expectedDeltaRow? (w : World) (module : Name) : Option String :=
  let firstBase? :=
    w.searchPath.findSome? fun dirIndex =>
      (w.model[dirIndex]!.base?.bind (·[module]?)).map (dirIndex, ·)
  let artifact? :=
    w.searchPath.findSome? fun dirIndex => (w.model[dirIndex]!.artifacts[module]?).map (dirIndex, ·)
  match artifact? with
  | none => none
  | some (dirIndex, line) =>
    if firstBase? == some (dirIndex, line) then none else some s!"{module}:{line}"

/-- Makes the transaction fail that `failAt` counts down to. -/
def failWhenDue (failAt : IO.Ref (Option Nat)) : IO Unit := do
  let isDue ←
    failAt.modifyGet fun
      | some 0 => (true, none)
      | some (n + 1) => (false, some n)
      | none => (false, none)
  if isDue then
    throw <| .userError "injected failure"

/--
Starts a maintainer for the directories `searchPath` of the workspace, which waits
`removalDelayMs` milliseconds before it removes the data of a deleted artifact.
-/
def startMaintainer
    (d : TestDir) (workspace : FilePath) (dirs : Array FilePath) (searchPath : Array Nat)
    (failAt : IO.Ref (Option Nat)) (removalDelayMs : Nat)
    : IO TestMaintainer := do
  d.startMaintainer (← d.startIndexFiles workspace) (searchPath.map (dirs[·]!)) fun config => {
    config with
    beforeCommit := failWhenDue failAt
    removalDelayMs
  }

/-- A random search path: some of the three directories, in a random order. -/
def randomSearchPath : IO (Array Nat) := do
  let mut path := #[0, 1, 2]
  -- A random order.
  for i in [0:3] do
    let j ← IO.rand i 2
    path := path.swapIfInBounds i j
  return path.extract 0 (← IO.rand 1 3)

def World.new (d : TestDir) (removalDelayMs : Nat) (hasAllEvents : Bool) : IO World := do
  let workspace ← d.createWorkspace "ws"
  let dirs := #[d.path / "pkg0" / "lib", d.path / "pkg1" / "lib", d.path / "pkg2" / "lib"]
  for dir in dirs do
    IO.FS.createDirAll dir
  let searchPath ← randomSearchPath
  let failAt ← IO.mkRef none
  let maintainer ← startMaintainer d workspace dirs searchPath failAt removalDelayMs
  return {
    d
    workspace
    dirs
    searchPath
    maintainer
    failAt
    removalDelayMs
    hasAllEvents
    model := #[{}, {}, {}]
    ops := #[s!"search path {searchPath}"]
  }

/--
Sends `command`, without `hasAllEvents` only with probability 2/3. Returns whether it sent it.
-/
def World.maybeSend (w : World) (command : Maintainer.Command) : IO Bool := do
  if !w.hasAllEvents then
    if (← IO.rand 0 2) == 0 then
      return false
  w.maintainer.maintainer.send command
  return true

/-- Writes the base file of the directory `dirIndex` of the model, or removes it. -/
def World.writeBase (w : World) (dirIndex : Nat) : IO Unit := do
  let path := baseFileOf w.dirs[dirIndex]!
  match w.model[dirIndex]!.base? with
  | some base =>
    writeBaseFile path (base.toArray.map fun (module, line) => definitionIlean module line)
  | none => Storage.removeFileIfExists path

/-- One random operation. -/
def World.step (w : World) : IO World := do
  let dirIndex ← IO.rand 0 2
  let dir := w.dirs[dirIndex]!
  let module := moduleNames[← IO.rand 0 (moduleNames.size - 1)]!
  let artifact := modToFilePath dir module "ilean"
  match ← IO.rand 0 9 with
  | 0 | 1 | 2 =>
    let line ← IO.rand 1 3
    writeArtifact dir (definitionIlean module line)
    let isSent ← w.maybeSend (.artifactsChanged #[artifact])
    return {
      w with
      model :=
        w.model.modify dirIndex fun m => { m with artifacts := m.artifacts.insert module line }
      ops := w.ops.push s!"write {module}:{line} in {dirIndex}, event: {isSent}"
    }
  | 3 | 4 =>
    Storage.removeFileIfExists artifact
    let isSent ← w.maybeSend (.artifactsChanged #[artifact])
    return {
      w with
      model := w.model.modify dirIndex fun m => { m with artifacts := m.artifacts.erase module }
      ops := w.ops.push s!"remove {module} in {dirIndex}, event: {isSent}"
    }
  | 5 | 6 =>
    -- A base file with some modules: with the lines of the artifacts of the directory, or others.
    let mut base : Std.TreeMap Name Nat Name.quickCmp := {}
    for m in moduleNames do
      match ← IO.rand 0 2 with
      | 0 => pure ()
      | 1 => base := base.insert m ((w.model[dirIndex]!.artifacts[m]?).getD 1)
      | _ => base := base.insert m (← IO.rand 1 3)
    let w := { w with model := w.model.modify dirIndex fun m => { m with base? := some base } }
    w.writeBase dirIndex
    let isSent ← w.maybeSend (.baseFilesChanged #[baseFileOf dir])
    return { w with ops := w.ops.push s!"base file {base.toArray} in {dirIndex}, event: {isSent}" }
  | 7 =>
    let w := { w with model := w.model.modify dirIndex fun m => { m with base? := none } }
    w.writeBase dirIndex
    let isSent ← w.maybeSend (.baseFilesChanged #[baseFileOf dir])
    return { w with ops := w.ops.push s!"no base file in {dirIndex}, event: {isSent}" }
  | 8 =>
    (← w.maintainer.maintainer.stop).wait
    let searchPath ← randomSearchPath
    let maintainer ← startMaintainer w.d w.workspace w.dirs searchPath w.failAt w.removalDelayMs
    return {
      w with
      searchPath
      maintainer
      ops := w.ops.push s!"restart with the search path {searchPath}"
    }
  | _ =>
    let count ← IO.rand 0 2
    w.failAt.set (some count)
    return { w with ops := w.ops.push s!"the transaction after {count} more fails" }

/--
Whether the model says what the index holds for `module`. The delta keeps the data of a directory
that is not on the search path, for other servers of the delta whose search path has it. So the
model says nothing about a module whose only artifacts are in such directories.
-/
def World.isChecked (w : World) (module : Name) : Bool :=
  (w.searchPath.any fun dirIndex => w.model[dirIndex]!.artifacts.contains module)
    || w.model.all fun m => ! m.artifacts.contains module

/-- The lines of the checked modules in the index and the rows of the delta, with the model's. -/
structure Comparison where
  lines : Array (Option Nat)
  expectedLines : Array (Option Nat)
  deltaRows : Array String
  expectedDeltaRows : Array String
deriving Repr

def Comparison.isEqual (c : Comparison) : Bool :=
  c.lines == c.expectedLines && c.deltaRows == c.expectedDeltaRows

def World.compare (w : World) : IO Comparison := do
  let reader ← w.d.openReader w.maintainer.maintainer.layers ignoreLayerErrors
  let modules := moduleNames.filter w.isChecked
  let isCheckedRow (row : String) : Bool := modules.any fun module => row.startsWith s!"{module}:"
  return {
    lines := ← modules.mapM (readDefinitionLine? reader ·)
    expectedLines := modules.map w.expectedLine?
    deltaRows := (← readDeltaModules w.maintainer.files.deltaFile).filter isCheckedRow
    expectedDeltaRows := modules.filterMap w.expectedDeltaRow?
  }

def World.fail (w : World) (seed : Nat) (phase : String) (c : Comparison) : IO Unit :=
  throw <| .userError s!"seed {seed}, {phase}:\
    \n{repr c}\
    \noperations:\
    \n{"\n".intercalate w.ops.toList}"

/--
One random sequence of `stepCount` operations, with the seed `seed`. The seed also selects whether
the maintainer removes the data of deleted artifacts only after a quiet time, and whether each
change has an event.
-/
def runSequence (seed stepCount : Nat) : IO Unit :=
  withTestDir fun d => do
    IO.setRandSeed seed
    let mut w ←
      World.new d (removalDelayMs := if seed % 2 == 0 then 0 else 30) (hasAllEvents := seed % 4 < 2)
    for _ in [0:stepCount] do
      w ← w.step
      if (← IO.rand 0 3) == 0 then
        w.maintainer.waitIdle
    w.failAt.set none
    if w.hasAllEvents then
      -- A module can wait for another attempt after a failed transaction, and the removal of the
      -- data of a deleted artifact for a quiet time.
      let deadline := (← IO.monoMsNow) + 10000
      -- The maintainer creates the delta in its task, so the first comparison waits for it.
      w.maintainer.waitIdle
      let mut c ← w.compare
      while !c.isEqual && (← IO.monoMsNow) < deadline do
        IO.sleep 20
        w.maintainer.waitIdle
        c ← w.compare
      if !c.isEqual then
        w.fail seed "after events only" c
    w.maintainer.sendAndWait (.fullScan (hasRemovalDelay := false))
    let c ← w.compare
    if !c.isEqual then
      w.fail seed "after a full scan" c
    (← w.maintainer.maintainer.stop).wait

/-- Runs the sequences with the seeds below `seedCount` and prints the first failures. -/
def runSequences (seedCount stepCount : Nat) : IO Unit := do
  let mut failures := 0
  for seed in [0:seedCount] do
    try
      runSequence seed stepCount
    catch e =>
      failures := failures + 1
      if failures ≤ 3 then
        IO.println e
  IO.println s!"failed sequences: {failures}"

in_test_run
/-- info: failed sequences: 0 -/
#guard_msgs in
#eval runSequences 60 8
