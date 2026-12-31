module

meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Run

/-! Check the base and successor arms of Fin.cases. -/

namespace Lean.Kernel.VM.Core
open Lean Meta Elab Command

def prepend {α : Type} {n : Nat} (x : α) (xs : Fin n → α) (i : Fin (n+1)) : α :=
  Fin.cases x xs i

def noEntries {α : Type} : Fin 0 → α := Fin.elim0
opaque missingEntry : Fin 1 → Nat

def tile : Fin 2 → Fin 2 → Nat :=
  prepend (prepend 1 (prepend 2 noEntries)) (prepend (prepend 3 (prepend 4 noEntries)) noEntries)

opaque unknownRow : Fin 1 → Fin 2 → Nat

def partialTile : Fin 2 → Fin 2 → Nat :=
  prepend (prepend 1 (prepend 2 noEntries)) unknownRow

run_cmd liftTermElabM do
  for (prop, expected) in #[
      (← `(Fin.cases (motive := fun _ : Fin 4 => Nat) 11 (fun x => x.val+3) (0 : Fin 4) = 11), LBool.true),
      (← `(Fin.cases (motive := fun _ : Fin 4 => Nat) 11 (fun x => x.val+3) (3 : Fin 4) = 5), .true),
      (← `(Fin.cases (motive := fun _ : Fin 4 => Nat) 11 (fun x => x.val+3) (2 : Fin 4) = 5), .false),
      (← `(tile 0 0 = 1), .true),
      (← `(tile 0 1 = 2), .true),
      (← `(tile 1 0 = 3), .true),
      (← `(tile 1 1 = 3), .false),
      (← `(partialTile 0 1 = 2), .true),
      (← `(partialTile 1 1 = 2), .undef),
      (← `(prepend 7 noEntries 0 = 7), .true),
      (← `(prepend 7 missingEntry 0 = 7), .true),
      (← `(prepend 7 missingEntry 1 = 7), .undef),
      (← `(prepend 7 (prepend 8 noEntries) 1 = 8), .true),
      (← `(∀ i : Fin 3, prepend 0 (prepend 1 (prepend 2 noEntries)) i = i.val), .true),
      (← `(prepend 7 (fun i : Fin 3 => i.val) 2 = 1), .true),
      (← `(prepend 7 (fun i : Fin 3 => i.val) 1 = 1), .false),
      (← `(∀ i : Fin 3, prepend 0 (prepend 1 (fun _ : Fin 1 => 2)) i = i.val), .true),
      (← `(∀ i : Fin 8, Fin.cases (motive := fun _ => Nat) 0 (fun j => j.val+1) i = i.val), .true),
      (← `(∀ i : Fin 8, Fin.cases (motive := fun _ => Nat) 0 (fun j => j.val) i = i.val), .false)] do
    let type ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars type))
    unless evaluate (← getEnv).toKernelEnv e == expected do logError m!"wrong result at {e}"

-- The two arms have the same type but can produce different constructors.
def optionEntry (i : Fin 2) : Option Nat := Fin.cases none (fun k => some k.val) i

def optionRow (i : Fin 2) : Nat → Option Nat :=
  Fin.cases (motive := fun _ => Nat → Option Nat) (fun _ => none) (fun k n => some (k.val + n)) i

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (term, expected) in [
      (← `((optionEntry 0).isSome), LBool.false),
      (← `((optionEntry 1).isSome), .true),
      (← `((prepend (some 1) (fun _ : Fin 1 => none) 1).isSome), .false),
      (← `((prepend [] (fun i : Fin 1 => [i.val]) 1).isEmpty), .false),
      (← `((optionRow 0 42).isSome), .false),
      (← `((optionRow 1 42).getD 0 == 42), .true)] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let ref := Spec.evalBool (.kernel env) e 10000
    let result := evaluate env e
    unless ref == expected && result == expected do
      logError m!"got {result}, specification {ref}, expected {expected} for {e}"

end Lean.Kernel.VM.Core
