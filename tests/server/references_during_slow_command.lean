import Lean.Data.Lsp
open IO Lean Lsp

/-!
Tests that the references of a file stay available after an edit while a slow command runs: the
file worker writes the rows of the commands before the first command that blocks. The new version
moves the references down by one line, so only its rows can give these lines before the slow command
ends.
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

/-- The lines of the references to `a`, with its definition, by the request `id`. -/
def readReferenceLines (id : Nat) (uri : DocumentUri) : Ipc.IpcM (Array Nat) := do
  Ipc.writeRequest ⟨
    id,
    "textDocument/references",
    {
      textDocument := { uri }
      position := ⟨0, 4⟩
      context := { includeDeclaration := true }
      : ReferenceParams
    }
  ⟩
  let .response _ result ← readAnswer id
    | throw <| .userError "references failed"
  let locations ← IO.ofExcept (fromJson? (α := Array Location) result)
  return (locations.map (·.range.start.line)).qsort (· < ·)

def main : IO Unit := do
  Ipc.runWith "lean" #["--server"] do
    let hIn ← Ipc.stdin
    hIn.write (← FS.readBinFile "init_vscode_1_47_2.log")
    hIn.flush
    discard <| Ipc.readResponseAs 0 InitializeResult
    Ipc.writeNotification ⟨"initialized", InitializedParams.mk⟩
    let uri := "file:///references_during_slow_command.lean"
    let text :=
      "def a := 1\
        \ndef b := a + a\n"
    Ipc.writeNotification ⟨
      "textDocument/didOpen",
      {
        textDocument := { uri, languageId := "lean", version := 1, text }
        : DidOpenTextDocumentParams
      }
    ⟩
    Ipc.writeRequest
      ⟨1, "$/lean/waitForILeans", { uri? := some uri, version? := some 1 : WaitForILeansParams }⟩
    discard <| readAnswer 1
    IO.println s!"version 1: {← readReferenceLines 2 uri}"
    -- The new version moves `b` down by one line and ends with a command that runs for a minute.
    let slowText :=
      "def a := 1\
        \n\
        \ndef b := a + a\
        \n#eval IO.sleep 60000\n"
    Ipc.writeNotification ⟨
      "textDocument/didChange",
      {
        textDocument := { uri, version := some 2 }
        contentChanges := #[.fullChange slowText]
        : DidChangeTextDocumentParams
      }
    ⟩
    let mut id := 3
    let mut lines := #[]
    let deadline := (← IO.monoMsNow) + 30000
    while lines != #[0, 2, 2] && (← IO.monoMsNow) < deadline do
      IO.sleep 50
      lines ← readReferenceLines id uri
      id := id + 1
    IO.println s!"version 2 during the slow command: {lines}"
    Ipc.shutdown id
    discard Ipc.waitForExit
