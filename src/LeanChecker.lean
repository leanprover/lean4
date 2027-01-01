/-
Copyright (c) 2023 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison, Sebastian Ullrich
-/
import Lean.Replay
import LeanExport.Parse

open Lean

@[extern "lean_kernel_disable_vm"]
private opaque disableVM : BaseIO Unit

def println (msg : String) (silent : Bool) : IO Unit :=
  unless silent do
    IO.println msg

def checkExport (args : List String) (silent : Bool) : IO UInt32 := do
  let [exportFile] := args |
    throw <| IO.userError s!"Exactly one export file expected but got: {args}"
  IO.FS.withFile exportFile .read fun handle => do
    let exportEnv ← LeanExport.parseStream (.ofHandle handle)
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
exit code. `--no-vm` forces replay with the ordinary kernel reduction procedure.
-/
def main (args : List String) : IO UInt32 := do
  let (flags, args) := args.partition fun s => s.startsWith "-"
  unless "--from-export" ∈ flags && flags.all (· ∈ ["--from-export", "--silent", "--no-vm"]) do
    throw <| IO.userError "usage: leanchecker [--silent] [--no-vm] --from-export FILE"
  if "--no-vm" ∈ flags then disableVM
  checkExport args ("--silent" ∈ flags)
