import Lean

open Lean Elab Language Language.Lean

/-!
When the header is reused for a new version of a file, its info tree must be kept, in the header
snapshot as well as in the header's command state. A header that moved, e.g. below a new comment,
is reused as well, and its tree is rebuilt with the new positions. The commands below a header
whose text changed are not reused, even where they did not move: their messages hold line numbers.
-/

def run (input : String) (old? : Option InitialSnapshot) : IO InitialSnapshot := do
  let ictx := Parser.mkInputContext input "<input>"
  let setup (stx : HeaderSyntax) :
      ProcessingT IO (Except Language.Lean.HeaderProcessedSnapshot SetupImportsResult) :=
    return .ok { mainModuleName := `Test, isModule := stx.isModule, imports := stx.imports, opts := {} }
  -- reset by each import
  unsafe enableInitializersExecution
  let snap ← process setup old? { ictx with }
  for s in (toSnapshotTree snap).getAll do
    for msg in s.diagnostics.msgLog.toList do
      IO.println s!"{msg.pos.line}:{msg.pos.column}: {← msg.data.toString}"
  return snap

/-- Positions of the header and import nodes in the header info tree, if any. -/
def headerInfoPos (snap : InitialSnapshot) : Option (List (Option String.Pos.Raw)) := do
  let processed := (← snap.result?).processedSnap.get
  let .context _ (.node (.ofCommandInfo header) imports) ← processed.metaSnap.get.infoTree? | none
  let importPos := imports.toList.map fun
    | .node (.ofCommandInfo imp) _ => imp.stx.getPos?
    | _ => none
  return header.stx.getPos? :: importPos

/-- Like `headerInfoPos`, for the copy of the tree in the header's command state. -/
def cmdStateInfoPos (snap : InitialSnapshot) : Option (Option String.Pos.Raw) := do
  let cmdState := (← snap.processedResult.get).cmdState
  let .context _ (.node (.ofCommandInfo header) _) ← cmdState.infoState.trees[0]? | none
  return header.stx.getPos?

/-- Whether both snapshots hold the very same imported environment. -/
unsafe def sameEnv (snap1 snap2 : InitialSnapshot) : Bool := Id.run do
  let some st1 := snap1.processedResult.get | false
  let some st2 := snap2.processedResult.get | false
  ptrEq st1.cmdState.env st2.cmdState.env

#eval show IO Unit from do
  let snap1 ← run "import Init.Prelude\nimport Init.Core\n" none
  IO.println (repr (headerInfoPos snap1, cmdStateInfoPos snap1))
  -- header moved: reused
  let snap2 ← run "-- comment\n\nimport Init.Prelude\nimport Init.Core\n" snap1
  IO.println (repr (headerInfoPos snap2, cmdStateInfoPos snap2))
  IO.println s!"reused: {unsafe sameEnv snap1 snap2}"
  -- header unchanged: reused
  let snap3 ← run "-- comment\n\nimport Init.Prelude\nimport Init.Core\ndef x := 1\n" snap2
  IO.println (repr (headerInfoPos snap3, cmdStateInfoPos snap3))
  IO.println s!"reused: {unsafe sameEnv snap2 snap3}"
  -- imports changed
  let snap4 ← run "import Init.Prelude\n" snap3
  IO.println (repr (headerInfoPos snap4, cmdStateInfoPos snap4))
  IO.println s!"reused: {unsafe sameEnv snap3 snap4}"
  -- blank lines replace a comment of the same size: the header is reused, but the command, which
  -- keeps its byte offset, must report its message at the new line
  let snap5 ← run "--xx\nimport Init.Prelude\n#check Nat\n" snap4
  let snap6 ← run "\n\n\n\n\nimport Init.Prelude\n#check Nat\n" snap5
  IO.println s!"reused: {unsafe sameEnv snap5 snap6}"
