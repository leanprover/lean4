module

meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Run

/-! Check array slicing, empty arrays and the corresponding VM instructions. -/

namespace Lean.Kernel.VM.Core
open Lean Meta Elab Command

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (prop, expected, op) in [
      (← `((#[2,3,5,7].extract 1 4).getD 2 0 = 7), LBool.true, ``Array.extract),
      (← `((#[2,3,5,7].extract 1 9).size = 3), .true, ``Array.extract),
      (← `((#[2,3,5,7].extract 3 2).size = 1), .false, ``Array.extract),
      (← `((#[2,3,5,7].extract 9 10).size = 0), .true, ``Array.extract),
      (← `((((Array.empty : Array Nat).push 4).getD 0 2) = 4), .true, ``Array.empty),
      (← `(((Array.emptyWithCapacity 1000000000 : Array Bool).push true).size = 1), .true,
        ``Array.emptyWithCapacity)] do
    let type ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars type))
    let some p := compile env e 512 | logError m!"could not compile {e}"; continue
    unless p.val.decls.any (fun d => match d.op with
      | .prim _ key _ => key == op
      | _ => false) do logError m!"missing {op} for {e}"
    unless evaluate env e == expected do logError m!"wrong result at {e}"
end Lean.Kernel.VM.Core
