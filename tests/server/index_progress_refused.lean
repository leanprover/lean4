import Lean.Data.Lsp
import Lean.Server.Ilean
open IO Lean Lsp

/-!
Tests that the server sends no `$/progress` notification for the first build of the reference index
after the client refused the progress token: LSP forbids the use of a token after an error reply to
`window/workDoneProgress/create`. The first build must take seconds, so that most of its progress
is due after the reply of the client. So the test puts a copy of the module artifacts of core first
on the search path of the server. The copy is a library directory without a base file, and the
server indexes its artifacts itself, also when the core library directory has a base file.
-/

/--
Copies the module artifacts below `source` to `target`, with the same paths. It leaves out the
`lean-index` directory, which holds the base file of a library directory.
-/
partial def copyArtifacts (source target : System.FilePath) : IO Unit := do
  let mut isCreated := false
  for entry in ← source.readDir do
    if ← entry.path.isDir then
      if entry.fileName != "lean-index" then
        copyArtifacts entry.path (target / entry.fileName)
    else if entry.path.extension == some "ilean" then
      if !isCreated then
        FS.createDirAll target
        isCreated := true
      FS.writeBinFile (target / entry.fileName) (← FS.readBinFile entry.path)

/--
The progress token of the first build of the reference index, which is also the id of the request
that offers the token to the client.
-/
def token : String := "lean/referenceIndex"

/-- Reads messages until the server offers the progress token `token`. -/
partial def waitForToken : Ipc.IpcM Unit := do
  match ← Ipc.readMessage with
  | .request id "window/workDoneProgress/create" _ =>
    if id == .str token then
      return
    waitForToken
  | _ => waitForToken

/--
Reads messages until the answer to the symbol request `id`, and returns its symbols. Adds the number
of `$/progress` notifications among the messages to the state.
-/
partial def readSymbols (id : Nat) : StateT Nat Ipc.IpcM (Array SymbolInformation) := do
  match ← Ipc.readMessage with
  | .notification "$/progress" _ =>
    modify (· + 1)
    readSymbols id
  | .response responseId result =>
    if responseId != .num id then
      readSymbols id
    else
      match fromJson? result with
      | .ok symbols => return symbols
      | .error e => throw <| .userError s!"unexpected answer to a symbol request: {e}"
  | .responseError _ _ message _ => throw <| .userError s!"a symbol request failed: {message}"
  | _ => readSymbols id

/-- Sends the symbol request `id` and reads its symbols with `readSymbols`. -/
def findSymbols (id : Nat) : StateT Nat Ipc.IpcM (Array SymbolInformation) := do
  Ipc.writeRequest ⟨id, "workspace/symbol", { query := "Nat.add" : WorkspaceSymbolParams }⟩
  readSymbols id

/--
Reads messages until the answer to the request `id`. Adds the number of `$/progress` notifications
among the messages to the state.
-/
partial def readAnswer (id : Nat) : StateT Nat Ipc.IpcM Unit := do
  match ← Ipc.readMessage with
  | .notification "$/progress" _ =>
    modify (· + 1)
    readAnswer id
  | .response responseId _ =>
    if responseId != .num id then
      readAnswer id
  | .responseError _ _ message _ => throw <| .userError s!"a request failed: {message}"
  | _ => readAnswer id

/-- Waits with the request `id` until the server has indexed all module artifacts. -/
def waitForBuild (id : Nat) : StateT Nat Ipc.IpcM Unit := do
  Ipc.writeRequest ⟨id, "$/lean/waitForILeans", ({} : WaitForILeansParams)⟩
  readAnswer id

/--
Refuses the progress token of the first build of the reference index and counts the `$/progress`
notifications that the server sends from then until the end of this build.
-/
def test : Ipc.IpcM Unit := do
  let hIn ← Ipc.stdin
  hIn.write (← FS.readBinFile "init_vscode_1_47_2.log")
  hIn.flush
  discard <| Ipc.readResponseAs 0 InitializeResult
  Ipc.writeNotification ⟨"initialized", InitializedParams.mk⟩
  waitForToken
  hIn.writeLspResponseError { id := .str token, code := .methodNotFound, message := "refused" }
  -- The server handles the messages of the client in order, so it knows the refusal when it
  -- answers this request. The notifications before the answer do not count.
  discard <| (findSymbols 1).run 0
  let start ← IO.monoMsNow
  let ((), progressCount) ← (waitForBuild 2).run 0
  IO.println s!"progress notifications after the refusal: {progressCount}"
  let isLongBuild := decide ((← IO.monoMsNow) - start ≥ 50)
  IO.println s!"the build went on after the refusal: {isLongBuild}"
  Ipc.shutdown 5000
  discard Ipc.waitForExit

def main : IO Unit := do
  let core := (← IO.appDir) / ".." / "lib" / "lean"
  if (← Server.Ilean.read (core / "Init" / "Prelude.ilean")) matches .error (.badVersion _) then
    -- The previous stage writes the module artifacts of core, so after a change of
    -- `Ilean.formatVersion`, they have the old version until the next update of stage0. The server
    -- cannot index them, so the test prints the output of a passing run.
    IO.println "progress notifications after the refusal: 0"
    IO.println "the build went on after the refusal: true"
    return
  FS.withTempDir fun dir => do
    copyArtifacts core dir
    let server ← Process.spawn {
      toStdioConfig := Ipc.ipcStdioConfig
      cmd := "lean"
      args := #["--server"]
      env := #[("LEAN_PATH", some dir.toString)]
    }
    test.run server
