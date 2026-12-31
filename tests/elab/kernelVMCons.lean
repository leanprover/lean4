module

meta import Lean
meta import all Lean.Kernel.VM.Core

/-! Check that bit-vector casts disappear and cons uses its primitive with a computed leading bit. -/

namespace Lean.Kernel.VM.Core
open Lean Elab Command Meta

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (prop, expected) in [
      (← `(BitVec.cast (show 4 = 4 from rfl) 5#4 = 5#4), LBool.true),
      (← `(BitVec.cast (Nat.add_comm 2 3) 2#5 = 3#5), .false),
      (← `(BitVec.cons true 0#0 = 1#1), .true),
      (← `(BitVec.cons false 6#3 = 6#4), .true),
      (← `(BitVec.cons true 6#3 = 14#4), .true),
      (← `(BitVec.cons (Nat.beq 1 2) 6#3 = 14#4), .false),
      (← `(BitVec.cons (Nat.beq 1 1) 3#63 = 9223372036854775811#64), .true)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    let some p := compile env e 512 | logError m!"could not compile {e}"; continue
    if p.val.decls.any (fun d => d.name == ``BitVec.cast) then
      logError m!"cast remains in {e}"
    let emitted := p.val.decls.any fun d => match d.op with
      | .prim _ ``BitVec.cons _ => true
      | _ => false
    if (e.find? (·.isConstOf ``BitVec.cons)).isSome && !emitted then
      logError m!"did not emit BitVec.cons for {e}"
    let actual := evaluate env e
    unless actual == expected do
      logError m!"unexpected result {actual} for {e}, expected {expected}"

end Lean.Kernel.VM.Core
