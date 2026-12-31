module

meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Run

/-! Check that nested branches with an unavailable arm are compiled once. -/

namespace Lean.Kernel.VM.Core.NumericTests
open Lean Meta Elab Command

def pick (c a b : Nat) := match c with
  | 0 => a
  | 1 => b
  | _ => a + b

def table (n m : Nat) := match n with
  | 0 => pick m 1 2
  | 1 => pick m 5 7
  | _ => pick m 9 10

run_cmd liftTermElabM do
  for (prop, expected) in [
      (← `(table 0 0 = 1),LBool.true),
      (← `(table 1 1 = 7),.true),
      (← `(table 1 3 = 7),.false),
      (← `(table 2 2 = 19),.true),
      (← `(∀ i : Fin 3, pick i.val 1 2 = i.val+1),.true)] do
    let type ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars type))
    unless evaluate (← getEnv).toKernelEnv e == expected do logError m!"wrong result at {e}"


opaque unavailable : Nat

def classify (n : Nat) : Nat :=
  match n with
  | 0 => 10 | 1 => 11 | 2 => 12 | 3 => 13
  | 4 => 14 | 5 => 15 | 6 => 16 | 7 => 17
  | 8 => 18 | 9 => 19 | 10 => 20 | 11 => 21
  | 12 => 22 | 13 => 23 | 14 => 24 | _ => unavailable

set_option maxHeartbeats 100000 in
run_cmd liftTermElabM do
  let prop ← Term.elabTermEnsuringType (← `(classify 15 = 0)) (mkSort .zero)
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars (← mkDecide (← instantiateMVars prop))
  let start ← IO.getNumHeartbeats
  unless evaluate (← getEnv).toKernelEnv e == .undef do throwError "unavailable branch"
  let work := (← IO.getNumHeartbeats) - start
  if work > 1000000 then throwError "repeated compilation under nested matches ({work} heartbeats)"

end Lean.Kernel.VM.Core.NumericTests
