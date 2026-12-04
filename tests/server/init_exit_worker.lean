import Lean.Data.Lsp
import Lean.Server.ReferenceIndex
open IO Lean Lsp

/-!
Tests that a file worker that runs without a watchdog starts, elaborates a file and exits: once with
the reference index in its `initialize` request, as the watchdog passes it, and once without, as in
the benchmarks that start a worker alone. With the reference index, the file worker must write the
final record of its file into the live layer.
-/

/-- Creates the live layer of a watchdog at `path`, as `ReferenceIndex.IndexFiles.start` does. -/
def createLiveLayer (path : System.FilePath) : IO Unit := do
  let db ← SQLite.Connection.open path
  Server.ReferenceIndex.configureMutable db .live (cacheKiB := 512)
  Server.ReferenceIndex.createSchema db .live
  db.close

/-- Waits until the live layer at `path` has the final record of a file worker. -/
def waitForFinalRecord (path : System.FilePath) : IO Unit := do
  let db ← SQLite.Connection.open path (isReadOnly := true)
  for _ in 0...1000 do
    if (← db.queryInt64? "SELECT count(*) FROM worker_final") != some 0 then
      db.close
      return
    IO.sleep 20
  throw <| .userError "the file worker wrote no final record into the live layer"

/-- The `initialize` request of VS Code, with the reference index of a watchdog in `dir?`. -/
def initializeParams (dir? : Option System.FilePath) : IO InitializeParams := do
  let log ← FS.readFile "init_vscode_1_47_2.log"
  let some body := (log.splitOn "\r\n\r\n")[1]?
    | throw <| .userError "the log holds no message"
  let params ← IO.ofExcept (Json.parse body >>= (·.getObjValAs? InitializeParams "params"))
  let opts := params.initializationOptions?.getD { hasWidgets? := none, logCfg? := none }
  return {
    params with
    initializationOptions? := some {
      opts with
      referenceIndex? := dir?.map fun dir => {
        livePath := dir / "live.db"
        deltaPath := dir / "delta.db"
        basePaths := #[]
        workerId := ⟨0⟩
      }
    }
  }

/--
Starts a worker with `params`, opens an empty file and waits for its diagnostics. Then runs
`afterDiagnostics` before the worker exits.
-/
def runWorker (params : InitializeParams) (afterDiagnostics : IO Unit) : IO Unit :=
  Ipc.runWith "lean" #["--worker"] do
    Ipc.writeRequest ⟨0, "initialize", params⟩

    let hIn ← Ipc.stdin
    hIn.write (←FS.readBinFile "open_empty.log")
    hIn.flush
    let diags? ← Ipc.collectDiagnostics 1 "file:///empty" 1
    assert! diags?.isSome
    afterDiagnostics

    Ipc.writeNotification ⟨"exit", Json.null⟩
    discard Ipc.waitForExit

def main : IO Unit := do
  FS.withTempDir fun dir => do
    createLiveLayer (dir / "live.db")
    runWorker (← initializeParams (some dir)) (waitForFinalRecord (dir / "live.db"))
  runWorker (← initializeParams none) (pure ())
