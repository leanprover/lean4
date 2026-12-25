import Lean
import Verif.Init.Data.Nat.BigRuntime

/-!
Checks that every function of `Init.Data.Nat.BigRuntime` exported to C has a correctness theorem
in `Verif.Init.Data.Nat.BigRuntime`.

An exported function `e` applies a glue function `NumRepr.g` to the runtime's `NumRepr`, or calls
another exported function. For the glue function, the check requires a theorem
`NumRepr.e_spec` or `NumRepr.g_spec` whose statement mentions `NumRepr.g`; for a call, it checks
the callee instead. Adding an export without a theorem fails the build of `tests/verif`.
-/

open Lean Meta

/-- The glue function that the exported function `e` applies to `rt`, after following calls of
other exported functions. -/
partial def exportHead (e : Name) : MetaM Name := do
  let some v := (← getConstInfo e).value? | throwError "{e} has no definition"
  lambdaTelescope v fun _ body => do
    let some h := body.getAppFn.constName? | throwError "{e} is not an application of a constant"
    if getExportNameFor? (← getEnv) h |>.isSome then exportHead h else return h

run_meta do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Init.Data.Nat.BigRuntime
    | throwError "Init.Data.Nat.BigRuntime is not imported"
  let mut checked : Nat := 0
  for e in env.header.moduleData[idx.toNat]!.constNames do
    let some sym := getExportNameFor? env e | continue
    let h ← exportHead e
    let candidates := [`Lean.Runtime.NumRepr ++ Name.mkSimple (e.getString! ++ "_spec"),
      h.appendAfter "_spec"]
    let ok ← candidates.anyM fun s => do
      let some ci := env.find? s | return false
      return ci.type.getUsedConstants.contains h
    unless ok do
      throwError "the export {sym} ({e}, applying {h}) has no theorem among {candidates}"
    checked := checked + 1
  if checked < 57 then
    throwError "only {checked} exports found in Init.Data.Nat.BigRuntime"
  logInfo m!"{checked} exports checked"
