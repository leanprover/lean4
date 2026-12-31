module

meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Spec

/-! Test dependent recursors with incompatible layouts at a known index or nil. -/

namespace Lean.Kernel.VM.Core.KnownCaseTests
open Lean Elab Command Meta

def Cell : Nat → Type
  | 0 => Int
  | _ + 1 => Fin 8

def cell (n : Nat) : Cell n :=
  Nat.casesOn (motive := Cell) n (-2 : Int) (fun _ => (6 : Fin 8))

def value (n : Nat) : Cell n → Nat :=
  Nat.casesOn (motive := fun m => Cell m → Nat) n Int.natAbs (fun _ => Fin.val)

def static : Cell 3 :=
  Nat.casesOn (motive := Cell) 3 (-2 : Int) (fun _ => (6 : Fin 8))

def dynamic (n : Nat) : Nat :=
  value (Nat.succ n) (cell (Nat.succ n))

def dependentSum (n : Nat) : Nat :=
  value (n + 4) (cell (n + 4))

def computedSum (n : Nat) : Nat :=
  value (2*n + 1) (cell (2*n + 1))

def dependentPower (n : Nat) : Nat :=
  value (2 ^ n) (cell (2 ^ n))

def tag : {_n : Nat // True} → Nat := Subtype.val

structure Index where
  Carrier : Type

def indices : Index := ⟨{_n : Nat // True}⟩

def observe (i : indices.Carrier) : Nat := value (tag i) (cell (tag i))

def split : ∀ n, Cell n → Nat
  | 0 => Int.natAbs
  | n+1 => fun x => value (n+1) x

def Cells : List Nat → Type
  | [] => Int
  | _::_ => Fin 8

def first (xs : List Nat) : Cells xs :=
  List.casesOn (motive := Cells) xs (-3 : Int) (fun _ _ => (6 : Fin 8))

structure Queue where
  items : List Nat

def readFirst (q : Queue) : Cells q.items := first q.items

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (prop, expected) in [
      (← `(Int.natAbs (first []) = 3), LBool.true),
      (← `(Int.natAbs (readFirst ⟨[]⟩) = 2), .false),
      (← `(Fin.val static = 6), LBool.true),
      (← `(Fin.val (cell 2) = 6), .true),
      (← `(Int.natAbs (cell 0) = 2), .true),
      (← `(value 0 (cell 0) = 1), .false),
      (← `(dynamic 7 = 6), .true),
      (← `(dependentSum 0 = 6), .true),
      (← `(dependentSum 9 = 2), .false),
      (← `(computedSum 5 = 6), .true),
      (← `(value (tag ⟨7,trivial⟩) (cell (tag ⟨7,trivial⟩)) = 6), .true),
      (← `(value (tag ⟨0,trivial⟩) (cell (tag ⟨0,trivial⟩)) = 6), .false),
      (← `(value (id 3) (cell (id 3)) = 6), .true),
      (← `(observe ⟨0,trivial⟩ = 2), .true),
      (← `(observe ⟨3,trivial⟩ = 2), .false),
      (← `(dependentPower 0 = 6), .true),
      (← `(dependentPower 12 = 2), .false),
      (← `(split 7 (cell 7) = 6), .true),
      (← `(split 0 (cell 0) = 6), .false),
      (← `(value 17 (cell 17) = 6), .true)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    let answer := evaluate env e
    unless answer == expected do
      logError m!"got {answer} for {e}, expected {expected}"
    unless Spec.evalBool (.kernel env) e 30000 == expected do
      logError m!"unexpected reference result for {e}"

end Lean.Kernel.VM.Core.KnownCaseTests
