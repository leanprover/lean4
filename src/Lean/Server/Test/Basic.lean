/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Lean.Server.RequestCancellation
public import Lean.Elab.Command
public meta import Lean.Elab.Command
import Init.Data.Array.QSort.Basic
import Init.Data.Char.Basic
import Init.Data.String.Length
import Init.Data.String.TakeDrop
import Init.Data.ToString.Macro
import Init.System.Platform
import Init.While

/-!
Helpers for the tests of the storage of the language server and of the reference index: a command
that runs a test scenario only in a run of the test suite, checks, requests that nobody cancels,
waits with a time limit, symbolic links, and temporary directories that release the resources of a
test at its end.
-/

namespace Lean.Server.Test
open System

/--
`in_test_run cmd` runs the command `cmd` only in a run of the test suite, which sets the environment
variable `LEAN_TEST_RUN`. Without this variable, it runs nothing and logs a note. This is the case
when the language server elaborates a test file that a person opened in an editor.

Put it before the `#eval` of each test scenario that changes files, starts processes or starts
tasks, and before the `#guard_msgs` of this `#eval`. The scenario then never runs in an editor,
where it would run again after each edit.
-/
syntax (name := inTestRun) "in_test_run" ppLine command : command

open Elab Command in
@[command_elab inTestRun]
public meta def elabInTestRun : CommandElab := fun stx => do
  if (← IO.getEnv "LEAN_TEST_RUN").isSome then
    elabCommand stx[1]
  else
    logInfo "not run: this command runs only in a run of the test suite, which sets the \
      environment variable LEAN_TEST_RUN"

/-- Throws the error `check failed: <what>` unless `cond` holds. -/
public def check (what : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw <| .userError s!"check failed: {what}"

/-- Runs `act` for a request that nobody cancels. -/
public def uncancelled {Result : Type} (act : CancellableM Result) : IO Result := do
  match ← act.run (← RequestCancellationToken.new) with
  | .ok result => return result
  | .error _ => throw <| .userError "the request was cancelled"

/--
Waits until `cond` holds, and throws the error `timeout: <what>` after 60 seconds. The limit only
ends tests that fail, so it is long enough for slow builds, for example those with sanitizers.
-/
public def waitUntil (what : String) (cond : IO Bool) : IO Unit := do
  let deadline := (← IO.monoMsNow) + 60000
  repeat
    if ← cond then
      return
    if (← IO.monoMsNow) ≥ deadline then
      throw <| .userError s!"timeout: {what}"
    IO.sleep 10

/--
The names of the entries of `dir`, sorted. The names of private and session directories of server
processes end in a random number, which becomes `*`: `private-*`, `session-*.lock`.
-/
public def readDirNames (dir : FilePath) : IO (Array String) := do
  let names := (← dir.readDir).map fun e => normalize e.fileName
  return names.qsort (· < ·)
where
  normalize (name : String) : String := Id.run do
    for pfx in #["private-", "session-"] do
      let some rest := name.dropPrefix? pfx
        | continue
      let rest := rest.toString
      let suffix := if rest.endsWith ".lock" then ".lock" else ""
      let number := (rest.dropEnd suffix.length).toString
      if number.length == 16 && number.all Char.isHexDigit then
        return s!"{pfx}*{suffix}"
    return name

/-- Whether `createSymlink` works here: Windows lacks `ln`. -/
public def isSymlinkSupported : Bool := !System.Platform.isWindows

/-- Creates a symbolic link at `link` to `target` with `ln`, because Lean cannot create links. -/
public def createSymlink (target link : FilePath) : IO Unit := do
  let out ← IO.Process.output { cmd := "ln", args := #["-s", target.toString, link.toString] }
  if out.exitCode != 0 then
    throw <| .userError s!"ln failed: {out.stderr}"

/--
A temporary directory of a test, with the resources that the test starts in it. `withTestDir`
releases them at its end, in reverse order, and then deletes the directory.
-/
public structure TestDir where
  /-- The path of the temporary directory of a test (`withTestDir`). -/
  path : FilePath
  /--
  The actions that release the resources that a test started in its temporary directory, in the
  order in which `TestDir.onRelease` added them. `withTestDir` runs them at its end, in reverse
  order.
  -/
  releases : IO.Ref (Array (IO Unit))

/-- Makes `withTestDir` run `release` at its end. -/
public def TestDir.onRelease (d : TestDir) (release : IO Unit) : IO Unit :=
  d.releases.modify (·.push release)

/--
Runs `act` in a new temporary directory. Afterwards, also after an error, runs the releases of the
resources that `act` started and deletes the directory. A file that is still open cannot be deleted
on Windows, so the delete is tried again for up to 60 seconds.
-/
public def withTestDir {Result : Type} (act : TestDir → IO Result) : IO Result := do
  let path ← IO.FS.createTempDir
  try
    let d := { path, releases := ← IO.mkRef #[] }
    try
      act d
    finally
      releaseAll d
  finally
    removeDir path
where
  /--
  Deletes the directory `path` of a test. A handle of a lock file closes when the last reference to
  its session or maintainer goes, and a background task that a release has stopped can hold such a
  reference for a moment.
  -/
  removeDir (path : FilePath) : IO Unit := do
    let deadline := (← IO.monoMsNow) + 60000
    repeat
      match ← (IO.FS.removeDirAll path).toBaseIO with
      | .ok () => return
      | .error e =>
        if (← IO.monoMsNow) ≥ deadline then
          throw e
      IO.sleep 20
  /-- Runs all releases of `d`, newest first, and then throws the first of their errors. -/
  releaseAll (d : TestDir) : IO Unit := do
    let mut error? := none
    for release in (← d.releases.get).reverse do
      try
        release
      catch e =>
        if error?.isNone then
          error? := some e
    if let some e := error? then
      throw e

end Lean.Server.Test
