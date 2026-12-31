module

meta import Lean
meta import all Lean.Kernel.VM.Core

/-! Check bit-vector shifts, complement and changes of width at the primitive boundary. -/

namespace Lean.Kernel.VM.Core
open Lean Elab Command Meta

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (prop,key,expected) in [
      (← `(BitVec.not 0#0 = 0#0), ``BitVec.not, LBool.true),
      (← `(BitVec.not 5#4 = 10#4), ``BitVec.not, .true),
      (← `(BitVec.not 0#64 = 18446744073709551615#64), ``BitVec.not, .true),
      (← `(BitVec.not 5#4 = 5#4), ``BitVec.not, .false),
      (← `(BitVec.shiftLeft 0#0 0 = 0#0), ``BitVec.shiftLeft, .true),
      (← `(BitVec.shiftLeft 5#4 2 = 4#4), ``BitVec.shiftLeft, .true),
      (← `(BitVec.shiftLeft 5#4 4 = 0#4), ``BitVec.shiftLeft, .true),
      (← `(BitVec.shiftLeft 5#4 33 = 0#4), ``BitVec.shiftLeft, .true),
      (← `(BitVec.shiftLeft 5#4 1 = 5#4), ``BitVec.shiftLeft, .false),
      (← `(BitVec.ushiftRight 13#4 2 = 3#4), ``BitVec.ushiftRight, .true),
      (← `(BitVec.ushiftRight 13#4 30 = 1#4), ``BitVec.ushiftRight, .false),
      (← `(BitVec.ushiftRight 0#0 0 = 0#0), ``BitVec.ushiftRight, .true),
      (← `(BitVec.setWidth 8 13#4 = 13#8), ``BitVec.setWidth, .true),
      (← `(BitVec.setWidth 2 13#4 = 1#2), ``BitVec.setWidth, .true),
      (← `(BitVec.zeroExtend 4 13#4 = 13#4), ``BitVec.zeroExtend, .true),
      (← `(BitVec.zeroExtend 8 13#4 = 253#8), ``BitVec.zeroExtend, .false),
      (← `(BitVec.truncate 0 5#4 = 0#0), ``BitVec.truncate, .true),
      (← `(BitVec.truncate 2 5#4 = 1#2), ``BitVec.truncate, .true)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    let some p := compile env e 512 | logError m!"could not compile {e}"; continue
    let emitted := p.val.decls.any fun d => match d.op with
      | .prim _ n _ => n == key
      | _ => false
    unless emitted do logError m!"did not emit {key} for {e}"
    let actual := evaluate env e
    unless actual == expected do
      logError m!"unexpected result {actual} for {e}, expected {expected}"

end Lean.Kernel.VM.Core
