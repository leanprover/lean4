import Lean.Server.Test.ReferenceIndex

/-!
Tests the file handling of the reference index across processes, in particular for Windows, where
an open file cannot be deleted or replaced unless it was opened for that:

1. While this process holds a base file open and reads an artifact again and again, a second
   process replaces both. This process keeps its old view of the base file, a new open sees the new
   file, and each read of the artifact gives the old or the new artifact as a whole.
2. A killed watchdog releases its locks, so that the next session removes its live directory.
   Windows can release the locks with a short delay, so the test tries several times.
-/

open Lean Server Lsp ReferenceIndex SQLite Test

/-- The line of the definition `A.d` of `definitionIlean` in the base file of `db`. -/
def definitionLine? (db : Connection) : IO (Option Int64) :=
  db.queryInt64? "SELECT r.line FROM ref r JOIN ident i ON i.id = r.ident_id \
    JOIN name n ON n.id = i.name_id WHERE n.value = 'A.d'"

def lean : IO String := return (← IO.appPath).toString

/-- Replaces the base file once and the artifact many times. -/
def replacerScript : String :=
  "\ndef main (args : List String) : IO Unit := do\
    \n  let [dir] := args | throw (IO.userError \"usage: dir\")\
    \n  let dir : System.FilePath := dir\
    \n  IO.FS.replaceFile (dir / \"new.db\") (dir / \"core.db\")\
    \n  for i in [0:200] do\
    \n    let src := if i % 2 == 0 then dir / \"A2.ilean\" else dir / \"A1.ilean\"\
    \n    IO.FS.writeBinFile (dir / \"A.ilean.tmp\") (← IO.FS.readBinFile src)\
    \n    IO.FS.replaceFile (dir / \"A.ilean.tmp\") (dir / \"A.ilean\")\n"

def replacement : IO Unit :=
  withTestDir fun d => do
    let dir := d.path
    writeBaseFile (dir / "core.db") #[definitionIlean `A 1]
    writeBaseFile (dir / "new.db") #[definitionIlean `A 2]
    (definitionIlean `A 1).write (dir / "A1.ilean")
    (definitionIlean `A 2).write (dir / "A2.ilean")
    (definitionIlean `A 1).write (dir / "A.ilean")
    IO.FS.writeFile (dir / "replacer.lean") replacerScript
    let old ← openBase (dir / "core.db")
    IO.println s!"before: {← definitionLine? old}"
    let child ←
      IO.Process.spawn {
        cmd := ← lean
        args := #["--run", (dir / "replacer.lean").toString, dir.toString]
      }
    let mut reads := 0
    let mut failures := #[]
    repeat
      let isDone := (← child.tryWait).isSome
      match ← Ilean.read (dir / "A.ilean") with
      | .ok { ilean := i, .. } =>
        if i.module == `A then
          reads := reads + 1
      | .error e => failures := failures.push (toString e)
      if isDone then
        break
    IO.println s!"replacer: {← child.wait}"
    IO.println s!"artifact reads: {decide (reads > 0)}, failures: {failures}"
    IO.println s!"old connection: {← definitionLine? old}"
    old.close
    let new ← openBase (dir / "core.db")
    IO.println s!"new open: {← definitionLine? new}"
    new.close

in_test_run
/--
info: before: (some 1)
replacer: 0
artifact reads: true, failures: #[]
old connection: (some 1)
new open: (some 2)
-/
#guard_msgs in
#eval replacement

/--
Sets up the index files of a watchdog, prints its live directory and waits until it is killed. The
stop after the wait keeps the index files, and thus their locks, in use during the wait.
-/
def sessionScript : String :=
  "\nimport Lean.Server.ReferenceIndex\
    \ndef main (args : List String) : IO Unit := do\
    \n  let [ws, sysroot] := args | throw (IO.userError \"usage: ws sysroot\")\
    \n  let s ← Lean.Server.ReferenceIndex.IndexFiles.start ws sysroot none\
    \n  IO.println s.workspaceSession.privateDir\
    \n  (← IO.getStdout).flush\
    \n  IO.sleep 60000\
    \n  s.stop\n"

/--
The kill of a server process releases its locks: the next session removes the live directory of the
killed process. While the process runs, another session keeps this directory.
-/
def killedSession : IO Unit :=
  withTestDir fun d => do
    let dir := d.path
    let ws ← d.createWorkspace "ws"
    IO.FS.writeFile (dir / "session.lean") sessionScript
    let child ←
      IO.Process.spawn {
        cmd := ← lean
        args := #["--run", (dir / "session.lean").toString, ws.toString, (dir / "sysroot").toString]
        stdout := .piped
      }
    let liveDir : System.FilePath := (← child.stdout.getLine).trimAscii.copy
    IO.println s!"live directory of the child: {← liveDir.pathExists}"
    (← IndexFiles.start ws (dir / "sysroot") none).stop
    IO.println s!"after the start of another session, while the child runs: \
      {← liveDir.pathExists}"
    child.kill
    discard <| child.wait
    waitUntil "a session after the kill removes the live directory" do
      let s ← IndexFiles.start ws (dir / "sysroot") none
      s.stop
      return !(← liveDir.pathExists)

in_test_run
/--
info: live directory of the child: true
after the start of another session, while the child runs: true
-/
#guard_msgs in
#eval killedSession
