import Lean.Data.Lsp
open IO Lean Lsp

/-!
Tests that a file worker that restarts after an import change does not exit in the middle of a
message.

The test stops reading in the middle of a large message, so that the worker blocks in the write.
Then it changes the imports and gives the worker time to exit.
-/

def uri : DocumentUri := "file:///test.lean"

def text : String := "#eval IO.println (String.ofList (List.replicate 1000000 'a'))\n"

/--
Reads the header of the next message and returns the size of the message body.
Returns `none` at the end of the stream.
-/
def readHeader? (h : FS.Stream) : IO (Option Nat) := do
  let mut size? := none
  repeat
    let line ← h.getLine
    if line.isEmpty then
      return none
    if line == "\r\n" then
      break
    if let ["Content-Length", value] := line.trimAscii.copy.splitOn ": " then
      size? := value.toNat?
  return size?

/-- Reads a message body of `size` bytes. Fails if the stream ends before that. -/
def readBody (h : FS.Stream) (size : Nat) : IO Unit := do
  let mut remaining := size
  while remaining > 0 do
    let chunk ← h.read (USize.ofNat remaining)
    if chunk.isEmpty then
      throw <| IO.userError s!"The worker exited in the middle of a message of {size} bytes."
    remaining := remaining - chunk.size

def main : IO Unit := do
  Ipc.runWith "lean" #["--worker"] do
    let hIn ← Ipc.stdin
    let hOut ← Ipc.stdout
    hIn.write (← FS.readBinFile "init_vscode_1_47_2.log")
    hIn.flush
    Ipc.writeNotification ⟨"textDocument/didOpen", {
      textDocument := { uri, languageId := "lean", version := 1, text }
      : DidOpenTextDocumentParams
    }⟩

    -- Read up to the header of the diagnostics with the output of `#eval`.
    -- The pipe cannot hold the body, so the worker now blocks in the write.
    let mut size := 0
    repeat
      let some nextSize ← readHeader? hOut
        | throw <| IO.userError "The worker exited before it sent the diagnostics."
      size := nextSize
      if size ≥ 500000 then
        break
      readBody hOut size

    Ipc.writeNotification ⟨"textDocument/didChange", {
      textDocument := { uri, version? := some 2 }
      contentChanges := #[.fullChange ("import Init.Data.Nat.Basic\n" ++ text)]
      : DidChangeTextDocumentParams
    }⟩
    -- The worker starts to exit 200 ms after it sees the import change.
    IO.sleep 1000

    readBody hOut size
    repeat
      let some nextSize ← readHeader? hOut
        | break
      readBody hOut nextSize
    let exitCode ← Ipc.waitForExit
    if exitCode != 2 then
      throw <| IO.userError s!"Expected exit code 2 (restart request), got {exitCode}."
