module

import Lean

/-! Test instance search through class projections and instances with repeated class arguments. -/

universe u

class Parent (α : Type u) where
  tag : Nat

class Child (α : Type u) extends Parent α

class Pair (α β : Type u) where
  tag : Nat

instance diagonal {α : Type u} [Parent α] : Pair α α := ⟨Parent.tag α⟩

example {α : Type u} [i : Child α] : (inferInstance : Parent α) = i.toParent := rfl
example {α : Type u} [i : Child α] : (inferInstance : Pair α α) = @diagonal α i.toParent := rfl
example [i : Child (ULift.{1} Nat)] :
    (inferInstance : Pair (ULift.{1} Nat) (ULift.{1} Nat)) = @diagonal _ i.toParent := rfl

section
variable {α β : Type} [Child α]
example [i : Pair α β] : (inferInstance : Pair α β) = i := rfl
end

open Lean Meta
run_meta do
  withLocalDeclD `α (mkSort 1) fun α =>
  withLocalDeclD `β (mkSort 1) fun β =>
  withLocalDecl `i .instImplicit (mkApp (mkConst ``Child [0]) α) fun _ => do
    let pair := mkConst ``Pair [0]
    guard (← synthInstance? (mkApp2 pair α β)).isNone
    guard (← synthInstance? (mkApp2 pair α α)).isSome
    let m ← mkFreshExprMVar (mkSort 1)
    let goal ← mkFreshExprMVar (mkApp2 pair α m)
    let inst : SynthInstance.Instance := { val := mkConst ``diagonal [0], synthOrder := #[1] }
    guard (← SynthInstance.tryResolve goal inst).isSome
    guard ((← instantiateMVars m) == α)
