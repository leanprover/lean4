import Lean.Data.Lsp

/-!
Tests that the watchdog keeps running when it cannot start the process of a file worker, here
because the worker program does not exist. A request to the file gets a `workerCrashed` error. An
edit of the file tries the start again, and the shutdown still works.
-/

open IO Lean Lsp

def uri : DocumentUri := "file:///noWorker.lean"

/-- Reads the next response for any request, skipping notifications and server requests. -/
partial def readNextResponse : Ipc.IpcM JsonRpc.Message := do
  let msg ← Ipc.readMessage
  match msg with
  | .response .. | .responseError .. => return msg
  | _ => readNextResponse

/-- The response `msg` without the text of the operating system for the failed start. -/
def describe (msg : JsonRpc.Message) : String :=
  match msg with
  | .responseError id code message _ =>
    s!"{(toJson id).compress}: error {(toJson code).compress}: {(message.splitOn ": ").head!}"
  | .response id .. => s!"{(toJson id).compress}: result"
  | _ => s!"unexpected message {(toJson msg).compress}"

def hover (id : Nat) : Ipc.IpcM Unit :=
  Ipc.writeRequest ⟨id, "textDocument/hover",
    { textDocument := { uri }, position := ⟨0, 4⟩ : HoverParams }⟩

def test : Ipc.IpcM Unit := do
  let hIn ← Ipc.stdin
  hIn.write (← FS.readBinFile "init_vscode_1_47_2.log")
  hIn.flush
  discard <| Ipc.readResponseAs 0 InitializeResult
  Ipc.writeNotification ⟨"initialized", InitializedParams.mk⟩
  Ipc.writeNotification ⟨"textDocument/didOpen", {
    textDocument := { uri, languageId := "lean", version := 1, text := "def x := 1\n" }
    : DidOpenTextDocumentParams }⟩
  hover 1
  IO.println s!"request after the failed start: {describe (← readNextResponse)}"
  Ipc.writeNotification ⟨"textDocument/didChange", {
    textDocument := { uri, version := some 2 }
    contentChanges := #[.fullChange "def x := 2\n"]
    : DidChangeTextDocumentParams }⟩
  hover 2
  IO.println s!"request after an edit: {describe (← readNextResponse)}"
  Ipc.shutdown 3
  IO.println s!"watchdog exit code: {← Ipc.waitForExit}"

def main : IO Unit := do
  let proc ← Process.spawn {
    toStdioConfig := Ipc.ipcStdioConfig
    cmd  := "lean"
    args := #["--server"]
    env  := #[("LEAN_WORKER_PATH", some "/nonexistent/worker")]
  }
  test.run proc
