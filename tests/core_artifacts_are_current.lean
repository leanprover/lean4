import Lean.Server.Ilean

/-!
A helper of the test suite, not a test. It exits with code 0 if `lean` can read the module
artifacts of core in its build, and with code 1 if they have another format version than
`Lean.Server.Ilean.formatVersion`. The previous stage writes these artifacts, so after a change of
the format version they have the old version until the next update of stage0.
`skip_unless_core_artifacts_are_current` in `util.sh` runs this file.
-/

def main : IO UInt32 := do
  let prelude := (← IO.appDir) / ".." / "lib" / "lean" / "Init" / "Prelude.ilean"
  if (← Lean.Server.Ilean.read prelude) matches .error (.badVersion _) then
    return 1
  return 0
