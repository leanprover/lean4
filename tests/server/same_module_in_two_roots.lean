import Lean.Data.Lsp
open IO Lean Lsp

/-!
Tests the index results of two open documents with the same module name: two source roots have a
file at the same module path, as `Main.lean` in a root package and in a dependency. The live layer
has the rows of the newer file worker only, so the newer document gets its results with its own
URI, and the older document gets no results and no wrong ones. A wait for the older document does
not hang. After the newer document is closed, the older document gets its results again.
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

/-- The references at `position` of the document `uri`, with the request id `id`. -/
def findReferences (id : Nat) (uri : DocumentUri) (position : Lsp.Position)
    : Ipc.IpcM (Array Location) := do
  Ipc.writeRequest ⟨
    id,
    "textDocument/references",
    {
      textDocument := { uri }
      position
      context := { includeDeclaration := true }
      : ReferenceParams
    }
  ⟩
  IO.ofExcept (fromJson? (← readResult id))

/-- Waits until the server finalized `version` of the document `uri`, with the request id `id`. -/
def waitForVersion (id : Nat) (uri : DocumentUri) (version : Nat) : Ipc.IpcM Unit := do
  let params : WaitForILeansParams := { uri? := some uri, version? := some version }
  Ipc.writeRequest ⟨id, "$/lean/waitForILeans", params⟩
  discard <| readResult id

/-- The lines of `locations` and whether all of them are in the document `uri`. -/
def describe (locations : Array Location) (uri : DocumentUri) : String :=
  s!"lines {locations.map (·.range.start.line)}, all in this document: \
    {locations.all (·.uri == uri)}"

def main : IO Unit := do
  FS.withTempDir fun dir => do
    let dep := dir / "dep"
    let root := dir / "root"
    FS.createDirAll (dep / "scripts")
    FS.createDirAll (root / "scripts")
    let rootText := "def rootDefinition := 1\n#check rootDefinition\n"
    let depText := "\n\n\ndef depDefinition := 1\n#check depDefinition\n#check depDefinition\n"
    FS.writeFile (root / "scripts" / "mine.lean") rootText
    FS.writeFile (dep / "scripts" / "mine.lean") depText
    let rootUri := System.Uri.pathToUri (root / "scripts" / "mine.lean")
    let depUri := System.Uri.pathToUri (dep / "scripts" / "mine.lean")
    let proc ←
      Process.spawn {
        toStdioConfig := Ipc.ipcStdioConfig
        cmd := "lean"
        args := #["--server"]
        cwd := root
        env := #[("LEAN_SRC_PATH", some (System.SearchPath.toString [dep, root]))]
      }
    ReaderT.run (r := proc) do
      let hIn ← Ipc.stdin
      hIn.write (← FS.readBinFile "init_vscode_1_47_2.log")
      hIn.flush
      discard <| Ipc.readResponseAs 0 InitializeResult
      Ipc.writeNotification ⟨"initialized", InitializedParams.mk⟩
      let openDocument (uri : DocumentUri) (text : String) : Ipc.IpcM Unit :=
        Ipc.writeNotification ⟨
          "textDocument/didOpen",
          {
            textDocument := { uri, languageId := "lean", version := 1, text }
            : DidOpenTextDocumentParams
          }
        ⟩
      openDocument rootUri rootText
      waitForVersion 1 rootUri 1
      IO.println s!"older document alone: {describe (← findReferences 2 rootUri ⟨1, 7⟩) rootUri}"
      openDocument depUri depText
      waitForVersion 3 depUri 1
      IO.println s!"newer document: {describe (← findReferences 4 depUri ⟨4, 7⟩) depUri}"
      IO.println s!"older document while the newer one is open: \
        {describe (← findReferences 5 rootUri ⟨1, 7⟩) rootUri}"
      Ipc.writeNotification ⟨
        "textDocument/didChange",
        {
          textDocument := { uri := rootUri, version := some 2 }
          contentChanges := #[.fullChange (rootText ++ "#check rootDefinition\n")]
          : DidChangeTextDocumentParams
        }
      ⟩
      waitForVersion 6 rootUri 2
      IO.println "a wait for the older document returns"
      let closeParams : DidCloseTextDocumentParams := { textDocument := { uri := depUri } }
      Ipc.writeNotification ⟨"textDocument/didClose", closeParams⟩
      Ipc.writeNotification ⟨
        "textDocument/didChange",
        {
          textDocument := { uri := rootUri, version := some 3 }
          contentChanges := #[.fullChange (rootText ++ "#check rootDefinition\n\n")]
          : DidChangeTextDocumentParams
        }
      ⟩
      waitForVersion 7 rootUri 3
      IO.println s!"older document after the close of the newer one: \
        {describe (← findReferences 8 rootUri ⟨1, 7⟩) rootUri}"
      Ipc.shutdown 9
      discard Ipc.waitForExit
