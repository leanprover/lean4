import Lean

/-!
Tests iota reduction of recursor applications in the kernel and in `Meta.whnf`, which instantiate
the recursor rule's leading lambdas directly. Covers nested inductives (where the constructor has
fewer parameters than the recursor), extra arguments after the major premise, universe levels,
K-like recursors, and structure eta for the major premise.
-/

inductive Tree (α : Type u) where
  | node : α → List (Tree α) → Tree α

noncomputable def Tree.size {α : Type u} (t : Tree α) : Nat :=
  Tree.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ => Nat)
    (fun _ _ ih => ih + 1) 0 (fun _ _ ih₁ ih₂ => ih₁ + ih₂) t

-- Kernel
example : (Tree.node 1 [Tree.node 2 [], Tree.node 3 [Tree.node 4 []]]).size = 4 := by decide
example : (Tree.node (ULift.up.{3} 1) [Tree.node (ULift.up 2) []]).size = 2 := by decide

-- Extra arguments after the major premise
example : (Nat.rec (motive := fun _ => Nat → Nat) (fun x => x) (fun _ ih x => ih x + 2) 3) 10 = 16 :=
  rfl

-- K-like recursor
example (h : 1 = 1) : (Eq.rec (motive := fun _ _ => Nat) 5 h : Nat) = 5 := rfl

-- Structure eta for the major premise
example (p : Nat × Nat) : (Prod.rec (motive := fun _ => Nat) (fun a b => a + b) p : Nat) = p.1 + p.2 :=
  rfl

open Lean Meta Elab Term in
/-- info: 4 -/
#guard_msgs in
#eval show TermElabM _ from do
  let e ← elabTerm (← `((Tree.node 1 [Tree.node 2 [], Tree.node 3 [Tree.node 4 []]]).size)) none
  let e ← instantiateMVars e
  logInfo m!"{← withTransparency .all <| reduce e}"

open Lean Meta Elab Term in
/-- info: [12, 11, 10] -/
#guard_msgs in
#eval show TermElabM _ from do
  let e ← elabTerm (← `(Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => []) (fun n ih x => (x + n) :: ih x) 3 10)) none
  let e ← instantiateMVars e
  logInfo m!"{← reduce e}"
