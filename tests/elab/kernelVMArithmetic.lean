module

meta import Lean
meta import Lean.Kernel.VM.Core

/-! Test overloaded arithmetic on primitive representations. -/

namespace Lean.Kernel.VM.CoreTests
open Lean Meta Elab Command

def square [Mul α] (n : α) := n * n

run_cmd liftTermElabM do
  for (prop, expected) in #[
      (← `((2 : Nat) + 2 = 4), LBool.true),
      (← `(@HAdd.hAdd Nat Nat Nat ⟨Nat.sub⟩ 7 3 = 4), .true),
      (← `(@HAdd.hAdd Nat Nat Nat ⟨Nat.sub⟩ 7 3 = 10), .false),
      (← `(@square Nat ⟨Nat.add⟩ 4 = 8), .true),
      (← `(Nat.log2 0 = 0), .true), (← `(Nat.log2 1 = 1), .false),
      (← `(Nat.log2 7 = 2), .true), (← `(Nat.log2 8 = 2), .false),
      (← `(Nat.log2 (2 ^ 32000) = 32000), .true),
      (← `(Nat.powMod 0 0 0 = 1), .true),
      (← `(Nat.powMod 3 4 0 = 81), .true),
      (← `(Nat.powMod 11 0 1 = 0), .true),
      (← `(Nat.powMod 7 3 11 = 2), .true),
      (← `(Nat.powMod 3 4 5 = 0), .false),
      (← `(Nat.powMod (2^98+1) 3 (2^98) = 1), .true),
      (← `(∀ i : Fin 4, Nat.powMod 2 i.val 3 = 1), .false),
      (← `((5 : Fin 12) ^ 2 = 1), .true),
      (← `((4 : Nat) * 3 = 11), .false),
      (← `((4 : Nat) ^ 3 = 64), .true),
      (← `((9 : Nat) % 4 = 1), .true),
      (← `((3 : Nat) + 4 ≤ 8), .true),
      (← `(square (3 : Nat) = 8), .false),
      (← `((2 : Int) + 2 = 4), .true),
      (← `((4 : Int) * (-3) = -11), .false),
      (← `((-4 : Int) ^ 3 = -64), .true),
      (← `((-9 : Int) % 4 = 3), .true),
      (← `((3 : Int) + (-4) ≤ -1), .true),
      (← `(square (-3 : Int) = 9), .true),
      (← `((2 : Nat) = 2 ∧ 3 < 5), .true),
      (← `((2 : Nat) = 3 ∨ 1 = 2), .false),
      (← `(((2 : Nat) = 3) ↔ (1 = 2)), .true)] do
    let type ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars type))
    unless Core.evaluate (← getEnv).toKernelEnv e == expected do logError m!"wrong result at {e}"
end Lean.Kernel.VM.CoreTests
