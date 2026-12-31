module

meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Spec

/-! Test list traversals receiving a separate proof for each element. -/

namespace Lean.Kernel.VM.Core.Tests.PMap
open Lean Elab Command Meta

noncomputable def tagged (xs : List Nat) : List {n // n ∈ xs} :=
  xs.pmap (@Subtype.mk Nat (fun n => n ∈ xs)) (fun _ h => h)

noncomputable def sums (k : Nat) (xs : List Nat) : List Nat :=
  xs.pmap (P := fun _ => True) (fun n _ => n + k) (fun _ _ => trivial)

theorem allMem {α : Type} (xs : List α) : ∀ a ∈ xs, a ∈ xs := fun _ h => h

noncomputable def attach {α : Type} (xs : List α) : List {f // f ∈ xs} :=
  xs.pmap (@Subtype.mk α (fun f => f ∈ xs)) (allMem xs)

def functions := [fun x : Nat => x + 1, fun x => x * 2]

opaque trivialProof : True := trivial

def useMaker {α : Type} (mk : α → True → {_x : α // True}) (x : α) : α :=
  (mk x trivialProof).val

def hold {α : Type} (x : α) : α := useMaker (@Subtype.mk α (fun _ => True)) x

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (prop, expected) in [
      (← `((tagged []).length = 0), LBool.true),
      (← `((tagged [2,3,7]).length = 3), .true),
      (← `(List.beq ((tagged (List.range 10)).map Subtype.val) (List.range 10) = true), .true),
      (← `((attach functions).length = 2), .true),
      (← `(((attach functions).map fun f => f.val 3).sum = 10), .true),
      (← `(((attach functions).map fun f => f.val 3).sum = 9), .false),
      (← `(hold (fun x : Nat => x + 1) 3 = 4), .true),
      (← `(hold (fun x : Nat => x + 1) 3 = 3), .false),
      (← `(hold 3 = 3), .true),
      (← `((sums 3 [1,2,4]).foldl Nat.add 0 = 16), .true),
      (← `((sums 4 [1,2,4]).foldl Nat.add 0 = 16), .false)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    let answer := evaluate env e
    unless answer == expected do
      logError m!"got {answer} for {e}, expected {expected}"
    unless Spec.evalBool (.kernel env) e 30000 == expected do
      logError m!"unexpected reference result for {e}"

end Lean.Kernel.VM.Core.Tests.PMap
