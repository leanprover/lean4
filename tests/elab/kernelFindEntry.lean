module
meta import all Lean.Environment
meta import Lean.Elab.Command

/-! The kernel lookup path should retain imported indices and agree with ordinary lookup on local and missing names. -/

open Lean

def kernelFindLocal := Nat.succ 1

run_meta do
  let env := (← getEnv).toKernelEnv
  for n in [``Nat, ``Nat.add, ``kernelFindLocal, `missingKernelEntry] do
    let e := env.findEntryForKernel? n
    unless (e.map (·.1.name)) == ((env.find? n).map (·.name)) do
      throwError "lookup mismatch for {n}"
    if n == ``Nat.add then
      unless e.isSome && e.map Prod.snd == env.getModuleIdxFor? n do
        throwError "missing imported entry or wrong index"
    if n == ``kernelFindLocal && e.isNone then throwError "missing local declaration"
    if n == `missingKernelEntry && e.isSome then throwError "unexpected declaration"

example : kernelFindLocal = 2 := rfl
