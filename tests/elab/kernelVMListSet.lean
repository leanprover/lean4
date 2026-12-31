module

meta import Lean
meta import all Lean.Kernel.VM.Core

/-! Update the first and last cells and preserve a list when the index is out of bounds. -/

namespace Lean.Kernel.VM.Core
open Lean Elab Command Meta

set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (prop,answer) in [
      (← `((List.set [2,3] 0 7).getD 0 1 = 7), LBool.true),
      (← `((List.set [2,3] 1 7).getD 0 1 = 2), .true),
      (← `((List.set [2,3] 1 7).getD 1 1 = 3), .false),
      (← `((List.set [2,3] 2 7).getD 1 1 = 3), .true),
      (← `((List.set [2,3] 20 7).length = 2), .true),
      (← `((List.set [] 0 7).length = 0), .true),
      (← `(List.set [2,3,4,5] 2 7 = [2,3,7,5]), .true),
      (← `(List.set [2,3,4,5] 5 7 = [2,3,4,5]), .true),
      (← `((List.set [2#8,3#8] 1 7#8).getD 1 1#8 = 7#8), .true)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    let some p := compile env e 512 | logError m!"could not compile {e}"; continue
    let emitted := p.val.decls.any fun d => match d.op with
      | .prim (.ternary 7 _) _ _ => d.name == ``List.set
      | _ => false
    unless emitted do logError m!"did not emit List.set for {e}"
    let actual := evaluate env e
    unless actual == answer do logError m!"unexpected result {actual} for {e}, expected {answer}"

end Lean.Kernel.VM.Core
