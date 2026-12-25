import Lean.Data.Lsp
open IO Lean Lsp

/-!
Tests the rows of the live layer after a file closes: the watchdog deletes the rows of the stopped
file worker, but keeps those of the file workers that still run. The files have no artifacts, so
their symbols come only from the live layer.
-/

def responseId? : JsonRpc.Message → Option JsonRpc.RequestID
  | .response id _ | .responseError id .. => some id
  | _ => none

/-- Reads messages until the answer to the request `id`. -/
partial def readAnswer (id : Nat) : Ipc.IpcM JsonRpc.Message := do
  let msg ← Ipc.readMessage
  if responseId? msg == some (id : JsonRpc.RequestID) then
    return msg
  readAnswer id

/-- The number of workspace symbols for `query`, by the request `id`. -/
def readSymbolCount (id : Nat) (query : String) : Ipc.IpcM Nat := do
  Ipc.writeRequest ⟨id, "workspace/symbol", { query : WorkspaceSymbolParams }⟩
  let .response _ result ← readAnswer id
    | throw <| .userError "workspace/symbol failed"
  return (← IO.ofExcept (fromJson? (α := Array SymbolInformation) result)).size

def main : IO Unit := do
  Ipc.runWith "lean" #["--server"] do
    let hIn ← Ipc.stdin
    hIn.write (← FS.readBinFile "init_vscode_1_47_2.log")
    hIn.flush
    discard <| Ipc.readResponseAs 0 InitializeResult
    Ipc.writeNotification ⟨"initialized", InitializedParams.mk⟩
    let uriA := "file:///live_rows_after_close_a.lean"
    let uriB := "file:///live_rows_after_close_b.lean"
    for (uri, text)
        in #[(uriA, "def closedFileSymbol := 1\n"), (uriB, "def openFileSymbol := 1\n")] do
      Ipc.writeNotification ⟨
        "textDocument/didOpen",
        {
          textDocument := { uri, languageId := "lean", version := 1, text }
          : DidOpenTextDocumentParams
        }
      ⟩
    for (id, uri) in #[((1 : Nat), uriA), (2, uriB)] do
      Ipc.writeRequest
        ⟨id, "$/lean/waitForILeans", { uri? := some uri, version? := some 1 : WaitForILeansParams }⟩
      discard <| readAnswer id
    IO.println s!"before the close: closed file {← readSymbolCount 3 "closedFileSymbol"}, \
      open file {← readSymbolCount 4 "openFileSymbol"}"
    Ipc.writeNotification
      ⟨"textDocument/didClose", { textDocument := { uri := uriA } : DidCloseTextDocumentParams }⟩
    -- The watchdog deletes the rows after the worker process exits.
    let mut id := 5
    let mut closedCount := 1
    let deadline := (← IO.monoMsNow) + 30000
    while closedCount != 0 && (← IO.monoMsNow) < deadline do
      IO.sleep 50
      closedCount ← readSymbolCount id "closedFileSymbol"
      id := id + 1
    IO.println s!"after the close: closed file {closedCount}, \
      open file {← readSymbolCount id "openFileSymbol"}"
    Ipc.shutdown (id + 1)
    discard Ipc.waitForExit
