/-
Copyright (c) 2023 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison, Sebastian Ullrich
-/
import Lean.Replay
import LeanExport.Parse

open Lean

def println (msg : String) (silent : Bool) : IO Unit :=
  unless silent do
    IO.println msg

def checkExport (args : List String) (silent : Bool) : IO UInt32 := do
  let [exportFile] := args |
    throw <| IO.userError s!"Exactly one export file expected but got: {args}"
  IO.FS.withFile exportFile .read fun handle => do
    let exportEnv ← LeanExport.parseStream (.ofHandle handle)
    -- Keeps the checking threads from contending on the reference counts of the declarations.
    let exportEnv ← unsafe Runtime.markPersistent exportEnv
    let env ← Lean.mkEmptyEnvironment
    try
      discard <| env.toKernelEnv.replay exportEnv.constMap
      println "Lean default kernel accepts the solution" silent
      return 0
    catch e =>
      println s!"Lean default kernel rejects the solution: {e}" silent
      return 1

/--
Run as `leanchecker --from-export FILE` to replay all declarations of the given `leanexport` output
into a fresh environment, using the kernel to check them. `--silent` suppresses all output but the
exit code. `--jobs=N` sets the number of worker threads checking declarations; the default is one
per hardware thread. Any other option is an error.
-/
def main (args : List String) : IO UInt32 := do
  let (flags, args) := args.partition fun s => s.startsWith "-"
  let usage := "usage: leanchecker --from-export [--silent] [--jobs=N] FILE"
  for flag in flags do
    if flag.startsWith "--jobs=" then
      match (flag.drop "--jobs=".length).toNat? with
      | some (n + 1) => IO.setMaxTaskWorkers (n + 1).toUInt32
      | _ => throw <| IO.userError s!"--jobs takes a worker count of at least 1: --jobs=N\n{usage}"
    else unless flag ∈ ["--silent", "--from-export"] do
      throw <| IO.userError s!"unknown option '{flag}'\n{usage}"
  unless "--from-export" ∈ flags do
    throw <| IO.userError usage
  checkExport args ("--silent" ∈ flags)
