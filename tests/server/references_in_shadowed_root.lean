import Lean.Data.Lsp
open IO Lean Lsp

/-!
Tests the index results of an open file whose module the source search path does not resolve to its
file: an earlier source root has the top directory of the module, here `scripts`, but not the file.
Lake puts dependencies before the root package, so this occurs for `scripts/` in a root package
with Mathlib. The results in the open file must stay.
-/

def main : IO Unit := do
  FS.withTempDir fun dir => do
    let dep := dir / "dep"
    let root := dir / "root"
    FS.createDirAll (dep / "scripts")
    FS.writeFile (dep / "scripts" / "other.lean") ""
    FS.createDirAll (root / "scripts")
    let text :=
      "def shadowedRootDefinition := 1\
        \n#check shadowedRootDefinition\n"
    FS.writeFile (root / "scripts" / "mine.lean") text
    let uri := System.Uri.pathToUri (root / "scripts" / "mine.lean")
    let srcPath := System.SearchPath.toString [dep, root]
    let proc ←
      Process.spawn {
        toStdioConfig := Ipc.ipcStdioConfig
        cmd := "lean"
        args := #["--server"]
        cwd := root
        env := #[("LEAN_SRC_PATH", some srcPath)]
      }
    ReaderT.run (r := proc) do
      let hIn ← Ipc.stdin
      hIn.write (← FS.readBinFile "init_vscode_1_47_2.log")
      hIn.flush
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
      Ipc.writeRequest
        ⟨3, "workspace/symbol", { query := "shadowedRootDefinition" : WorkspaceSymbolParams }⟩
      let symbols ← Ipc.readResponseAs 3 (Array SymbolInformation)
      IO.println s!"references: {refs.result.size}, symbols: {symbols.result.size}"
      Ipc.shutdown 4
      discard Ipc.waitForExit
