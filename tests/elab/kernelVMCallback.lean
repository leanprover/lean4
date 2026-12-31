module
meta import Lean
meta import all Lean.Kernel.VM.Core

/-! Specialize named callbacks on the element representation of the input list. -/

namespace Lean.Kernel.VM.Core.CallbackTests
open Lean Elab Command Meta

inductive Item where
  | leaf (n : Nat)
  | node (child : Item)

def accept (limit : Nat) (x : Item) :=
  match x with
  | .leaf n => decide (n ≤ limit)
  | .node _ => false

def leaf : Item → Bool := fun x => accept 10 x

def accepted (limit : Nat) := [Item.leaf 3, .leaf 4].all (accept limit)

structure Entry where
  tag : Nat
  valid : Bool
  key : Int

def pairs (n : Nat) (xs : List Nat) := xs.map (Prod.mk n)

def buildEntry (f : Nat → Bool → Int → Entry) := f 5 true (-1)

def makePair (f : Nat → Bool → Nat × Bool) := f 9 false

def applyTwo (f : Bool → Int → Entry) (x : Int) := f true x

def verifyPair (p : Fin 4) := ([1, 2] : List (Fin 3)).map (Prod.mk p)

inductive Op where
  | leaf (n : Nat)
  | branch (xs : List Op)

def every {α : Type} : List α → (α → Bool) → Bool
  | [], _ => true
  | x :: xs, p => p x && every xs p

def valid (k : Nat) : List Op → Bool
  | [] => true
  | .leaf n :: xs => n == k && valid k xs
  | .branch _ :: xs => valid k xs

mutual
  def checkOp (k : Nat) : Op → Bool
    | .leaf n => n == k
    | .branch xs => checkAll k xs
  def checkAll (k : Nat) : List Op → Bool
    | [] => true
    | x :: xs => checkOp k x && checkAll k xs
end

def input : List (List Op) := [[.leaf 3, .branch [.leaf 3]], [.leaf 3]]

inductive State where
  | start | done (n : Nat)

-- The list alone does not determine the arguments passed to the callback.
def run {α : Type} (initial : List α) (step : α → Nat → Nat) (x : α) : Nat :=
  step x initial.length

def one {α : Type} (initial : List α) (step : α → Nat) (x : α) : Nat :=
  step x + initial.length

def step : State → Nat → Nat
  | .start,n => n
  | .done v,n => v + n

def advance : State → Nat
  | .start => 0
  | .done v => v

def multi {α : Type} (initial : Inhabited α) (step : α → Nat → Nat) (x : α) : Nat :=
  step x (step initial.default 2)

set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  for (term, expected) in [
      (← `([Item.leaf 3, .leaf 5].all leaf), LBool.true),
      (← `([Item.leaf 3, .node (.leaf 5)].all leaf), .false),
      (← `((pairs 9 [1,2]).all (fun p => p.1 == 9)), .true),
      (← `((pairs 7 [1,2]).all (fun p => p.2 == 2)), .false),
      (← `((applyTwo (Entry.mk 7) (-1)).key == -1), .true),
      (← `((verifyPair 2).any (fun p => p.1.val + p.2.val == 4)), .true),
      (← `((buildEntry Entry.mk).tag == 5), .true),
      (← `((buildEntry Entry.mk).key == 1), .false),
      (← `((makePair Prod.mk).1 == 9), .true),
      (← `((makePair Prod.mk).2), .false),
      (← `(([1,2].zip [3,4]).all fun p => p.1 + 2 == p.2), .true),
      (← `(checkAll 3 [.leaf 3]), .true),
      (← `(checkAll 3 [.branch [.leaf 4]]), .false),
      (← `(every input (checkAll 3)), .true),
      (← `(every input (checkAll 2)), .false),
      (← `(every input (fun xs => checkAll 3 xs)), .true),
      (← `(every input (valid 3)), .true),
      (← `(every input (valid 2)), .false),
      (← `(every input (fun xs => valid 3 xs)), .true),
      (← `(run [State.start] step (.done 4) == 5), .true),
      (← `(one [State.start] advance (.done 4) == 4), .false),
      (← `(multi ⟨State.start⟩ step (.done 4) == 6), .true),
      (← `(accepted 3), .false),
      (← `(accepted 4), .true)] do
    let env := (← getEnv).toKernelEnv
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    unless evaluate env e == expected && Spec.evalBool (.kernel env) e 10000 == expected do
      logError m!"incorrect result {evaluate env e} for {e}"

end Lean.Kernel.VM.Core.CallbackTests
