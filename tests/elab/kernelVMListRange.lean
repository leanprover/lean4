module

meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Run

/-! Compile ranges with literal and computed bounds. Check order, empty ranges and size limits. -/

namespace Lean.Kernel.VM.Core
open Lean Elab Command Meta

run_cmd liftTermElabM do
  for (prop, expected) in [
      (← `((List.range 0).length = 0), LBool.true),
      (← `((List.range 1).toArray.getD 0 42 = 0), .true),
      (← `((List.range 5).toArray.getD 3 42 = 3), .true),
      (← `((List.range 4).toArray.getD 4 42 = 4), .false),
      (← `((List.range 3).length + (List.range 7).length = 10), .true),
      (← `((List.range 2).toArray.getD 1 4 = (List.range 4).toArray.getD 2 4), .false),
      (← `((List.range 512).foldl (· + ·) 0 = 130816), .true),
      (← `((let n := 128; (List.range (n+1)).length) = 129), .true),
      (← `((List.range 1048577).length = 1048577), .undef)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    let env := (← getEnv).toKernelEnv
    let some p := compile env e 512 | throwError "could not compile {e}"
    unless p.val.decls.any (fun d => d.name == ``List.range) do
      throwError "missing range primitive for {e}"
    let answer := evaluate env e
    unless answer == expected do
      logError "got {answer} for {e}, expected {expected}"

end Lean.Kernel.VM.Core
