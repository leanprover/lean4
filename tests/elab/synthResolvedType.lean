module
import Lean

/-!
Test type class generation with assigned and unassigned parameters. The type
that matches an instance must refer to actual variables in the current context.
-/

open Lean Meta

class Target.{u} (α : Type u) where
  value : α

instance : Target Nat := ⟨42⟩
instance : Target String := ⟨"ok"⟩

class Wrapped (α : Type) where
  value : α

instance [inst : Target α] : Wrapped α := ⟨inst.value⟩
instance [inst : Wrapped α] : Wrapped (Option α) := ⟨some inst.value⟩

example : Wrapped.value (α := Option Nat) = some 42 := rfl
example : Wrapped.value (α := Option String) = some "ok" := rfl

example (α : Type) [inst : Target α] :
    Wrapped.value (α := Option α) = some inst.value := rfl

private def checkNode (input key : Expr) (expected : Option Expr) : MetaM Unit := do
  let goal ← mkFreshExprMVar input
  let some node ← SynthInstance.mkGeneratorNode? key goal | throwError "no instances for {input}"
  guard (node.resolvedType? == expected)

run_meta do
  let α ← mkFreshExprMVar (mkSort .one)
  let input := mkApp (mkConst ``Wrapped) (mkApp (mkConst ``Option [.zero]) α)
  -- Keep the same key across assignments. Only the instantiated type changes.
  let key ← SynthInstance.mkTableKey input
  checkNode input key none
  let saved ← saveState
  for ty in [``Nat, ``String] do
    saved.restore
    α.mvarId!.assign (mkConst ty)
    checkNode input key (some (← instantiateMVars input))
    let found ← synthInstance input
    guard (← isDefEq (← inferType found) (← instantiateMVars input))
    checkWithKernel found
    -- A caller can enter the search directly with an assigned parameter.
    guard (← SynthInstance.main input 32).isSome
  saved.restore
  let u ← mkFreshLevelMVar
  let input := mkApp (mkConst ``Target [u]) (mkConst ``Nat)
  let key ← SynthInstance.mkTableKey input
  checkNode input key none
  assignLevelMVar u.mvarId! .zero
  checkNode input key (some (mkApp (mkConst ``Target [.zero]) (mkConst ``Nat)))
  guard (← SynthInstance.main input 32).isSome
  let found ← synthInstance input
  checkWithKernel found
