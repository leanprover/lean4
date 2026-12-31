module
meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Run

/-! Compile fixed-divisor loops and preserve both exits. Reject variable increments. -/
namespace Lean.Kernel.VM.Core.DivisionTests
open Lean Elab Command Meta

def digits : Nat → Nat → Nat
  | 0, _ => 0
  | f+1, x => if x < 10 then 0 else digits f (x / 10) + 1

def weighted : Nat → Nat → Nat
  | 0, _ => 7
  | f+1, x => if x ≤ 12 then 5 else 3 + weighted f (x / 11)

def remainder : Nat → Nat → Nat
  | 0, x => x
  | f+1, x => if 16 ≤ x then remainder f (x / 4) else x

def shifted : Nat → Nat → Nat
  | 0, x => x
  | f+1, x => if 1 < x then (shifted f (x / 2)).succ else 2

def dependentCost : Nat → Nat → Nat
  | 0, x => x
  | f+1, x => if x < 10 then 0 else dependentCost f (x / 10) + x

run_cmd liftTermElabM do
  for (prop, expected) in [
      (← `(dependentCost 2 123 = 136),true),
      (← `(digits 0 999 = 0),true),
      (← `(digits 10 9 = 1),false),
      (← `(digits 10 10 = 1),true),
      (← `(digits 42 (10 ^ 100) = 42),true),
      (← `(digits 5000 (2 ^ 4000) = 1204),true),
      (← `(weighted 1 13 = 10),true),
      (← `(weighted 2 13 = 8),true),
      (← `(weighted 1 12 = 5),true),
      (← `(remainder 3 1024 = 16),true),
      (← `(remainder 4 1024 = 16),false),
      (← `(shifted 200 (2 ^ 151) = 153),true)] do
    let prop ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars prop))
    let env := (← getEnv).toKernelEnv
    let some ⟨p,_⟩ := compile env e 1024 | throwError "failed to compile {e}"
    let optimized := p.decls.any fun d => d.op matches .prim _ _ (.division ..)
    if optimized == (e.find? (·.isConstOf ``dependentCost)).isSome then logError m!"unexpected loop selection at {e}"
    unless (Lean.Kernel.VM.run p 50000).answer == (if expected then .true else .false) do
      logError m!"unexpected result at {e}"

end Lean.Kernel.VM.Core.DivisionTests
