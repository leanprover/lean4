import Lean.Data.Lsp
open IO Lean Lsp

/-!
Tests that the language server announces the `$/lean/extraFoldingRanges` request in its
capabilities, so that clients can check for it before they send the request.
-/

def main : IO Unit := do
  Ipc.runWith "lean" #["--server"] do
    let hIn ← Ipc.stdin
    hIn.write (← FS.readBinFile "init_vscode_1_47_2.log")
    hIn.flush
    let initResp ← Ipc.readResponseAs 0 InitializeResult
    Ipc.writeNotification ⟨"initialized", InitializedParams.mk⟩
    let some leanCapabilities := initResp.result.capabilities.experimental?
      | throw <| IO.userError "the server announces no Lean-specific capabilities"
    if leanCapabilities.extraFoldingRangeProvider?.isNone then
      throw <| IO.userError "the server does not announce `extraFoldingRangeProvider`"

    Ipc.shutdown 1
    discard Ipc.waitForExit
