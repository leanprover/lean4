import Lean.Data.Lsp
open IO Lean Lsp

/-!
Tests that an open document whose imports fail keeps the reference data of its last build in the
index, as a document whose header does not parse does. The document is the core module
`Lean.Server.Test.Refs`, whose artifact the server indexes at its start. With a text whose import
does not exist, the symbol search still finds the two definitions of the artifact.
-/

/-- Reads messages until the answer to the request `id` and returns its result. -/
partial def readResult (id : Nat) : Ipc.IpcM Json := do
  match ← Ipc.readMessage with
  | .response responseId result =>
    if responseId == .num id then
      return result
    readResult id
  | .responseError responseId _ message _ =>
    if responseId == .num id then
      throw <| .userError s!"request {id} failed: {message}"
    readResult id
  | _ => readResult id

/-- The number of definitions that the symbol search finds for `LeanServerTestRefsTest0`. -/
def countSymbols (id : Nat) : Ipc.IpcM Nat := do
  Ipc.writeRequest
    ⟨id, "workspace/symbol", { query := "LeanServerTestRefsTest0" : WorkspaceSymbolParams }⟩
  let symbols : Array SymbolInformation ← IO.ofExcept (fromJson? (← readResult id))
  return symbols.size

/--
Waits until the server finds the definitions of the artifact: asks again every 100 milliseconds,
with the request ids from `id` on, for up to two minutes.
-/
partial def waitForIndex (id : Nat) (attempt : Nat := 0) : Ipc.IpcM Unit := do
  if (← countSymbols id) == 2 then
    return
  if attempt ≥ 1200 then
    throw <| .userError "the server did not index the core library"
  IO.sleep 100
  waitForIndex (id + 1) (attempt + 1)

def main : IO Unit := do
  let source :=
    (← IO.appDir) / ".." / "src" / "lean" / "Lean" / "Server" / "Test" / "Refs.lean"
  let uri := System.Uri.pathToUri (← FS.realPath source)
  Ipc.runWith "lean" #["--server"] do
    let hIn ← Ipc.stdin
    hIn.write (← FS.readBinFile "init_vscode_1_47_2.log")
    hIn.flush
    discard <| Ipc.readResponseAs 0 InitializeResult
    Ipc.writeNotification ⟨"initialized", InitializedParams.mk⟩
    waitForIndex 1000
    Ipc.writeNotification ⟨
      "textDocument/didOpen",
      {
        textDocument := {
          uri, languageId := "lean", version := 1, text := "import Does.Not.Exist\ndef x := 1\n"
        }
        : DidOpenTextDocumentParams
      }
    ⟩
    let params : WaitForILeansParams := { uri? := some uri, version? := some 1 }
    Ipc.writeRequest ⟨1, "$/lean/waitForILeans", params⟩
    discard <| readResult 1
    IO.println s!"definitions of the last build with a failed import: {← countSymbols 2}"
    Ipc.shutdown 3
    discard Ipc.waitForExit
