import Lean.CompactedRegion

open Lean

/-!
Header reuse must not depend on source positions: save a snapshot from a file whose header is
`import Lean`, then load it on files whose header has the same imports at different positions
(comment or blank lines above the imports, different spacing). The snapshot's header must be
reused instead of falling back to a fresh import, and the following command must be elaborated at
its position in the new file.

Reuse is observed through the profiler: the cumulative profile lists an `import` category only if
the imports were actually processed. A file with different imports serves as the control.
-/
unsafe def main : IO Unit := do
  let snap : System.FilePath := "./_tmp_incr_positions.snap"
  let deps := snap.addExtension "deps"
  let srcSave : System.FilePath := "./_tmp_incr_positions_save.lean"
  let srcLoad : System.FilePath := "./_tmp_incr_positions_load.lean"

  IO.FS.writeFile srcSave "import Lean\n"

  let baseArgs : Array String := #[
    "-Dlinter.all=false", "-DElab.inServer=true", "-Dprofiler=true", "-Dprofiler.threshold=100000"]

  let saveOut ← IO.Process.output {
    cmd := "lean"
    args := baseArgs ++ #[s!"--incr-header-save={snap}", srcSave.toString]
  }
  unless saveOut.exitCode = 0 do
    throw <| IO.userError
      s!"`--incr-header-save` failed (exit {saveOut.exitCode}):\nstdout:\n{saveOut.stdout}\nstderr:\n{saveOut.stderr}"

  let load (src : String) : IO String := do
    IO.FS.writeFile srcLoad src
    let out ← IO.Process.output {
      cmd := "lean"
      args := baseArgs ++ #[s!"--incr-load={snap}", srcLoad.toString]
    }
    unless out.exitCode = 0 do
      throw <| IO.userError
        s!"`--incr-load` failed on {repr src} (exit {out.exitCode}):\nstdout:\n{out.stdout}\nstderr:\n{out.stderr}"
    return out.stdout ++ out.stderr
  let imported (out : String) : Bool := (out.splitOn "\timport ").length > 1

  -- source and expected position of the `sorry` warning
  let cases : Array (String × String) := #[
    ("import Lean\nexample : True := sorry\n", ":2:0"),
    ("-- a comment\nimport Lean\nexample : True := sorry\n", ":3:0"),
    ("\n\nimport Lean\nexample : True := sorry\n", ":4:0"),
    ("/- a comment -/ import  Lean\nexample : True := sorry\n", ":2:0")]
  for (src, pos) in cases do
    let out ← load src
    if imported out then
      throw <| IO.userError s!"`--incr-load` should reuse the header on {repr src}; got:\n{out}"
    unless (out.splitOn pos).length > 1 do
      throw <| IO.userError
        s!"`--incr-load` should report the warning at `{pos}` on {repr src}; got:\n{out}"

  let out ← load "import Lean.Elab.Command\n"
  unless imported out do
    throw <| IO.userError
      s!"control: `--incr-load` with different imports should process them; got:\n{out}"

  IO.FS.removeFile snap
  IO.FS.removeFile deps
  IO.FS.removeFile srcSave
  IO.FS.removeFile srcLoad
