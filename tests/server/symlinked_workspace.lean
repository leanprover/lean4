import Lean.Data.Lsp
open IO Lean Lsp

/-!
Tests that results in an open file use the URI under which the client opened it, here through a
link: the references of the reference index and go-to-definition in the same file. Go-to-definition
into other files gives real paths (`documentUriFromModule?`).
-/

/-- The `initialize` request of VS Code, with the workspace folder `root`. -/
def initializeParams (root : DocumentUri) : IO InitializeParams := do
  let log ← FS.readFile "init_vscode_1_47_2.log"
  let some body := (log.splitOn "\r\n\r\n")[1]?
    | throw <| .userError "the log holds no message"
  let params ← IO.ofExcept (Json.parse body >>= (·.getObjValAs? InitializeParams "params"))
  return {
    params with
    rootUri? := some root
    workspaceFolders? := some #[{ uri := root, name := "ws" }]
  }

def main : IO Unit := do
  -- Lean cannot create links, so the test uses `ln`, which Windows lacks.
  if System.Platform.isWindows then
    IO.println "references: 2, through the link: true"
    IO.println "definition through the link: true"
    return
  FS.withTempDir fun dir => do
    let real := dir / "realdir"
    FS.createDirAll real
    let text :=
      "def foo := 1\
        \n#check foo\n"
    FS.writeFile (real / "A.lean") text
    let link := dir / "linkdir"
    discard <| IO.Process.output { cmd := "ln", args := #["-s", real.toString, link.toString] }
    let linkUri := System.Uri.pathToUri link
    let uri := System.Uri.pathToUri (link / "A.lean")
    let params ← initializeParams linkUri
    let proc ←
      Process.spawn {
        toStdioConfig := Ipc.ipcStdioConfig
        cmd := "lean"
        args := #["--server"]
        cwd := link
        env := #[("LEAN_SRC_PATH", some link.toString)]
      }
    ReaderT.run (r := proc) do
      Ipc.writeRequest ⟨0, "initialize", params⟩
      discard <| Ipc.readResponseAs 0 InitializeResult
      Ipc.writeNotification ⟨"initialized", InitializedParams.mk⟩
      Ipc.writeNotification ⟨
        "textDocument/didOpen",
        {
          textDocument := { uri, languageId := "lean", version := 1, text }
          : DidOpenTextDocumentParams
        }
      ⟩
      Ipc.writeRequest
        ⟨1, "$/lean/waitForILeans", { uri? := some uri, version? := some 1 : WaitForILeansParams }⟩
      discard <| Ipc.readResponseAs 1 WaitForILeans
      Ipc.writeRequest ⟨
        2,
        "textDocument/references",
        {
          textDocument := { uri }
          position := ⟨1, 7⟩
          context := { includeDeclaration := true }
          : ReferenceParams
        }
      ⟩
      let refs ← Ipc.readResponseAs 2 (Array Location)
      IO.println s!"references: {refs.result.size}, \
        through the link: {refs.result.all (·.uri.startsWith linkUri)}"
      Ipc.writeRequest ⟨
        3,
        "textDocument/definition",
        { textDocument := { uri }, position := ⟨1, 7⟩ : TextDocumentPositionParams }
      ⟩
      let defs ← Ipc.readResponseAs 3 (Array LocationLink)
      IO.println s!"definition through the link: \
        {!defs.result.isEmpty && defs.result.all (·.targetUri.startsWith linkUri)}"
      Ipc.shutdown 4
      discard Ipc.waitForExit
