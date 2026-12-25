import Lean.Server.Test.ReferenceIndex

/-!
Tests `lean --ilean-index`: it writes a base file of the reference index from the module artifacts
in a list file, fails for a missing artifact, and keeps the first of two artifacts of the same
module.
-/

open Lean Server ReferenceIndex Test

def lean (args : Array String) : IO IO.Process.Output := do
  IO.Process.output { cmd := (← IO.appPath).toString, args }

/-- Writes the artifacts of the modules `A` and `B` to `dir` with `lean -i`. -/
def writeArtifacts (dir : System.FilePath) : IO Unit := do
  IO.FS.writeFile (dir / "A.lean") "def foo : Nat := 1\n"
  IO.FS.writeFile (dir / "B.lean") "def bar : Nat := 2\n"
  for m in #["A", "B"] do
    let r ←
      lean #[
        "--root", dir.toString, "-i", (dir / s!"{m}.ilean").toString, (dir / s!"{m}.lean").toString
      ]
    if r.exitCode != 0 then
      throw <| .userError r.stderr

/--
Runs `lean --ilean-index` for the base file `dir/lean-index/core.db` and the artifacts `files`.
-/
def index (dir : System.FilePath) (files : List String) : IO IO.Process.Output := do
  let list := dir / "list"
  IO.FS.writeFile list (String.join (files.map fun (f : String) => s!"{dir / f}\n"))
  IO.FS.createDirAll (dir / "lean-index")
  lean #["--ilean-index", (dir / "lean-index" / "core.db").toString, list.toString]

/-- The base file holds the definitions of both artifacts, and the run leaves no temporary files. -/
def baseFile : IO Unit :=
  withTestDir fun d => do
    writeArtifacts d.path
    let r ← index d.path ["A.ilean", "B.ilean"]
    IO.println s!"exit code: {r.exitCode}"
    let reader ←
      d.openReader #[{ kind := .base, path := d.path / "lean-index" / "core.db" }] failOnLayerError
    withSession reader fun s => do
      for (m, decl) in #[("A", "foo"), ("B", "bar")] do
        let loc? ← s.findDefinition? (.const m decl)
        IO.println s!"{m}.{decl}: {loc?.map (·.range.start.line)}"
    IO.println s!"files: {(← (d.path / "lean-index").readDir).map (·.fileName)}"

in_test_run
/--
info: exit code: 0
A.foo: (some 0)
B.bar: (some 0)
files: #[core.db]
-/
#guard_msgs in
#eval baseFile

/-- A missing artifact fails the run. Of two artifacts of the same module, the first one counts. -/
def missingAndDuplicateArtifacts : IO Unit :=
  withTestDir fun d => do
    writeArtifacts d.path
    let r ← index d.path ["A.ilean", "C.ilean"]
    IO.println s!"missing artifact: {r.exitCode}, {r.stderr.startsWith "error: cannot read"}"
    let r ← index d.path ["B.ilean", "A.ilean", "A.ilean"]
    IO.println s!"duplicate module: {r.exitCode}, \
      {(r.stderr.splitOn "already holds the module").length == 2}"

in_test_run
/--
info: missing artifact: 1, true
duplicate module: 0, true
-/
#guard_msgs in
#eval missingAndDuplicateArtifacts

/--
An artifact of another format, for example from an older `lean`, makes the run exit with code 2
without a base file, so that a build can go on without one.
-/
def otherFormat : IO Unit :=
  withTestDir fun d => do
    writeArtifacts d.path
    -- The format version follows the magic value of 8 bytes.
    let path := d.path / "A.ilean"
    IO.FS.writeBinFile path ((← IO.FS.readBinFile path).set! 8 99)
    let r ← index d.path ["A.ilean", "B.ilean"]
    IO.println s!"exit code: {r.exitCode}, base file: \
      {← (d.path / "lean-index" / "core.db").pathExists}, leftovers: \
      {(← (d.path / "lean-index").readDir).size}"

in_test_run
/-- info: exit code: 2, base file: false, leftovers: 0 -/
#guard_msgs in
#eval otherFormat

/--
An empty artifact, as a failed write can leave it, is an error and not another format: a build
must not go on without a base file because of it.
-/
def emptyArtifact : IO Unit :=
  withTestDir fun d => do
    writeArtifacts d.path
    IO.FS.writeBinFile (d.path / "A.ilean") ByteArray.empty
    let r ← index d.path ["A.ilean", "B.ilean"]
    IO.println s!"exit code: {r.exitCode}, base file: \
      {← (d.path / "lean-index" / "core.db").pathExists}"

in_test_run
/-- info: exit code: 1, base file: false -/
#guard_msgs in
#eval emptyArtifact
