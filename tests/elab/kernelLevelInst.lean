import Lean

/-!
Test universe instantiation in the kernel when a declaration and the constants it uses have universe
parameters with the same names, in the same order or permuted, and when a declaration uses the same
recursor at different universe levels.
-/

universe u v

def pair (α : Type u) (β : Type v) : Type (max u v) := α × β

example (α : Type u) (β : Type v) : pair.{u, v} α β = Prod.{u, v} α β := rfl
example (α : Type v) (β : Type u) : pair.{v, u} α β = Prod.{v, u} α β := rfl
example (α : Type u) (β : Type u) : pair.{u, u} α β = Prod.{u, u} α β := rfl
example (α : Type 1) (β : Type v) : pair.{1, v} α β = Prod.{1, v} α β := rfl

inductive Tree (α : Type u) : Type u
  | leaf : Tree α
  | node : Tree α → α → Tree α → Tree α

/-- The recursive rules of `Tree.rec` mention `Tree.rec` and its universe levels. -/
noncomputable def Tree.fold {α : Type u} {β : Sort v} (b : β) (f : β → α → β → β) (t : Tree α) : β :=
  Tree.rec b (fun _ a _ l r => f l a r) t

open Tree in
example (α : Type u) (β : Type v) (a : α) (b : β) (f : β → α → β → β) (g : Nat → α → Nat → Nat) :
    ((node (node leaf a leaf) a leaf).fold b f, (node (node leaf a leaf) a leaf).fold 0 g,
      (node (node leaf (ULift.up.{v} a) leaf) (ULift.up.{v} a) leaf).fold b (fun l a r => f l a.down r)) =
    (f (f b a b) a b, g (g 0 a 0) a 0, f (f b a b) a b) := rfl

-- Both sides are stuck at `Tree.rec` applications with different universe levels.
example (α : Type u) (a : α) (x : Tree α) (g : Nat → α → Nat → Nat) (h : Type → α → Type → Type) :
    ((Tree.node x a .leaf).fold 0 g, (Tree.node x a .leaf).fold Nat h) =
    (g (x.fold 0 g) a 0, h (x.fold Nat h) a Nat) := rfl

open Lean in
run_meta do
  let env ← getEnv
  let u := Level.param `u
  let v := Level.param `v
  let test (us vs : List Level) (expected : Bool) := do
    unless (← ofExceptKernelException (Kernel.isDefEq env {} (mkConst ``pair us) (mkConst ``Prod vs))) == expected do
      throwError "expected {expected} for {us} and {vs}"
  test [u, v] [u, v] true
  test [v, u] [v, u] true
  test [u, v] [v, u] false
  test [v, u] [u, v] false
