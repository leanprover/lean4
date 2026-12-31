import Lean.CompactedRegion

open Lean

/-!
`--incr-load` on a file whose header has the same imports as the snapshot's, but different text
around them (comment or blank lines above the imports, different spacing). The following command
must be elaborated and its message reported at its position in the new file.

This includes a full snapshot loaded on a file whose header changed without moving the commands:
blank lines replace a comment of the same byte length, so the commands keep their byte offsets but
not their line numbers, and must not be reused with the old ones.
-/
unsafe def main : IO Unit := do
  let snap : System.FilePath := "./_tmp_incr_positions.snap"
  let deps := snap.addExtension "deps"
  let src : System.FilePath := "./_tmp_incr_positions.lean"

  let baseArgs : Array String := #["-Dlinter.all=false", "-DElab.inServer=true"]
  let run (flag : String) (input : String) : IO String := do
    IO.FS.writeFile src input
    let out ← IO.Process.output {
      cmd := "lean"
      args := baseArgs ++ #[s!"{flag}={snap}", src.toString]
    }
    unless out.exitCode = 0 do
      throw <| IO.userError
        s!"`{flag}` failed on {repr input} (exit {out.exitCode}):\nstdout:\n{out.stdout}\nstderr:\n{out.stderr}"
    return out.stdout ++ out.stderr
  -- loads the snapshot on `input` and expects the `sorry` warning at `pos`
  let check (input pos : String) : IO Unit := do
    let out ← run "--incr-load" input
    unless (out.splitOn pos).length > 1 do
      throw <| IO.userError
        s!"`--incr-load` should report the warning at `{pos}` on {repr input}; got:\n{out}"

  discard <| run "--incr-header-save" "import Lean\n"
  check "import Lean\nexample : True := sorry\n" ":2:0"
  check "-- a comment\nimport Lean\nexample : True := sorry\n" ":3:0"
  check "\n\nimport Lean\nexample : True := sorry\n" ":4:0"
  check "/- a comment -/ import  Lean\nexample : True := sorry\n" ":2:0"

  discard <| run "--incr-save" "--xx\nimport Lean\nexample : True := sorry\n"
  check "--xx\nimport Lean\nexample : True := sorry\n" ":3:0"
  check "\n\n\n\n\nimport Lean\nexample : True := sorry\n" ":7:0"

  IO.FS.removeFile snap
  IO.FS.removeFile deps
  IO.FS.removeFile src
