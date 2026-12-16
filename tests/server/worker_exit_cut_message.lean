import Lean.Data.Lsp
open IO Lean Lsp

/-!
Tests that the watchdog does not forward a cut message to the client when a file worker exits in
the middle of a message.

The file worker is the script `worker_exit_cut_message.sh`. It announces a large message, writes a
part of it and exits.
-/

def isFatalError (params : Json) : Bool :=
  match (fromJson? params : Except String LeanFileProgressParams) with
  | .ok params => params.processing.any (·.kind matches .fatalError)
  | .error _ => false

def main : IO Unit := do
  if System.Platform.isWindows then
    -- Windows cannot start a shell script as the file worker.
    return
  let worker := (← IO.currentDir) / "worker_exit_cut_message.sh"
  let server ← Process.spawn {
    toStdioConfig := Ipc.ipcStdioConfig
    cmd := "lean"
    args := #["--server"]
    env := #[("LEAN_WORKER_PATH", some worker.toString)]
  }
  ReaderT.run (r := server) do
    let hIn ← Ipc.stdin
    hIn.write (← FS.readBinFile "init_vscode_1_47_2.log")
    hIn.flush
    discard <| Ipc.readResponseAs 0 InitializeResult
    Ipc.writeNotification ⟨"initialized", InitializedParams.mk⟩

    hIn.write (← FS.readBinFile "open_empty.log")
    hIn.flush
    -- `Ipc.readMessage` fails on a message that is not valid JSON.
    -- The loop ends when the watchdog reports that the file worker crashed.
    repeat
      if let .notification "$/lean/fileProgress" (some params) ← Ipc.readMessage then
        if isFatalError (toJson params) then
          break

    Ipc.shutdown 1
    discard Ipc.waitForExit
