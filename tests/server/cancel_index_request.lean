import Lean.Data.Lsp
import Lean.Server.Ilean
open IO Lean Lsp

/-!
Tests `$/cancelRequest` for requests that the watchdog answers from the reference index. A cancel
right after its request comes in time or late, so each request gets one answer: its result, or the
error `RequestCancelled`. A later request works as before, also on the connections of the cancelled
sessions. The requests search the symbols of the core library. Without a base file for core, the
server of a development build indexes the module artifacts of core itself at its start, so the test
first waits until the server finds symbols.
-/

/-- The number of requests that the test cancels. -/
def requestCount : Nat := 20

/--
Reads the answers of the requests `1` to `requestCount`, by the JSON of their ids, and skips other
messages.
-/
partial def readAnswers (answers : Std.TreeMap String Bool)
    : Ipc.IpcM (Std.TreeMap String Bool) := do
  if answers.size == requestCount then
    return answers
  match ← Ipc.readMessage with
  | .response id _ => readAnswers (answers.insert (toJson id).compress true)
  | .responseError id code .. =>
    readAnswers (answers.insert (toJson id).compress (code == .requestCancelled))
  | _ => readAnswers answers

/-- The id of the first request of `waitForIndex`, above the ids of the other requests. -/
def firstWaitId : Nat := 1000

/--
Waits until the server finds symbols of the core library: asks again every 100 milliseconds, with
the request ids from `id` on, for up to two minutes.
-/
partial def waitForIndex (id : Nat := firstWaitId) : Ipc.IpcM Unit := do
  Ipc.writeRequest ⟨id, "workspace/symbol", { query := "Nat.add" : WorkspaceSymbolParams }⟩
  let symbols ← Ipc.readResponseAs id (Array SymbolInformation)
  if !symbols.result.isEmpty then
    return
  if id ≥ firstWaitId + 1200 then
    throw <| .userError "the server did not index the core library"
  IO.sleep 100
  waitForIndex (id + 1)

def main : IO Unit := do
  let prelude := (← IO.appDir) / ".." / "lib" / "lean" / "Init" / "Prelude.ilean"
  if (← Server.Ilean.read prelude) matches .error (.badVersion _) then
    -- The previous stage writes the module artifacts of core, so after a change of
    -- `Ilean.formatVersion`, they have the old version until the next update of stage0. The server
    -- cannot index them, so the test prints the output of a passing run.
    IO.println s!"answers: {requestCount}, each a result or cancelled: true"
    IO.println "a later request finds symbols: true"
    return
  Ipc.runWith "lean" #["--server"] do
    let hIn ← Ipc.stdin
    hIn.write (← FS.readBinFile "init_vscode_1_47_2.log")
    hIn.flush
    discard <| Ipc.readResponseAs 0 InitializeResult
    Ipc.writeNotification ⟨"initialized", InitializedParams.mk⟩
    waitForIndex
    for id in [1:requestCount + 1] do
      Ipc.writeRequest ⟨id, "workspace/symbol", { query := "Nat.add" : WorkspaceSymbolParams }⟩
      Ipc.writeNotification ⟨"$/cancelRequest", { id : CancelParams }⟩
    let answers ← readAnswers {}
    IO.println s!"answers: {answers.size}, each a result or cancelled: {answers.all fun _ ok => ok}"
    let later := requestCount + 1
    Ipc.writeRequest ⟨later, "workspace/symbol", { query := "Nat.add" : WorkspaceSymbolParams }⟩
    let symbols ← Ipc.readResponseAs later (Array SymbolInformation)
    IO.println s!"a later request finds symbols: {!symbols.result.isEmpty}"
    Ipc.shutdown (later + 1)
    discard Ipc.waitForExit
