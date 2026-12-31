module

meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Run

/-! Compile bounded universal and existential decisions. Exercise empty, complete and short scans. -/

namespace Lean.Kernel.VM.Core
open Lean Meta Elab Command

run_cmd liftTermElabM do
  for (prop, expected) in #[
      (← `(∀ i : Fin 0, i.val = 4), LBool.true),
      (← `(∀ i : Fin 8, i.val < 8), .true),
      (← `(∀ i : Fin 8, i.val < 7), .false),
      (← `(∀ i : Fin 4, i = i), .true),
      (← `(∀ i : Fin 4, i < 3), .false),
      (← `(∀ i : BitVec 0, i.toNat = 0), .true),
      (← `(∀ i : BitVec 5, i.toNat < 32), .true),
      (← `(∀ i : BitVec 5, i.toNat < 31), .false),
      (← `(∀ i : BitVec 4, i + 0 = i), .true),
      (← `(∀ i : BitVec 4, i + 1 = i), .false),
      (← `(∀ i < 8, i * i ≤ 64), .true),
      (← `(∀ i < 8, i * i ≤ 48), .false),
      (← `(Nat.allLTTR 8 (fun i _ => Nat.ble (i * i) 64) = true), .true),
      (← `(Nat.allLTTR 8 (fun i _ => Nat.ble (i * i) 48) = true), .false),
      (← `(∃ i < 8, i = 3), .true),
      (← `(∃ i < 8, i = 9), .false),
      (← `(∃ i < 0, i = 0), .false)] do
    let type ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars type))
    unless evaluate (← getEnv).toKernelEnv e == expected do logError m!"wrong result at {e}"
end Lean.Kernel.VM.Core

namespace Lean.Kernel.VM.Core
open Lean Meta Elab Command

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for term in [← `(decide (∀ i : Fin 7, i.val < 7)),
               ← `(decide (∀ i : BitVec 2, i.toNat < 4)),
               ← `(Nat.allLTTR 5 fun _ _ => true),
               ← `(Nat.anyLTTR 5 fun _ _ => true)] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let lib : Library env := {nums := numerals env, dec := decisions env}
    let compile := lower lib 1024
    let start ← IO.getNumHeartbeats
    unless (compile [] e .empty).isSome do throwError "expected {e}"
    let first ← IO.getNumHeartbeats
    for _ in [:4] do
      unless (compile [] e .empty).isSome do throwError "lost {e}"
    let last ← IO.getNumHeartbeats
    if last - first ≥ 3 * (first - start) then
      throwError "derived the range rule repeatedly for {e} ({first-start}, {last-first})"

end Lean.Kernel.VM.Core
