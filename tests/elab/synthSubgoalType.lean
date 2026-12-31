module
import Lean

/-!
Exercise type class subgoals after an earlier instance determines an output parameter.
Check backtracking, repeated subgoals and functions with unused arguments.
-/

class Code (α : Type) where
  value : Nat

instance : Code Nat := ⟨7⟩
instance : Code String := ⟨13⟩

class Choice (α : Type) (β : outParam Type) where
  f : α → β

instance : Choice Unit Nat := ⟨fun _ => 1⟩
instance : Choice Bool String := ⟨toString⟩

class Pair (α : Type) where
  value : Nat

class Missing (α : Type) where
  value : α

instance (priority := high) [Choice α β] [Code β] [Missing β] : Pair α := ⟨0⟩
instance [Choice α β] [a : Code β] [b : Code β] : Pair α := ⟨a.value + b.value⟩

example : Pair.value (α := Unit) = 14 := rfl
example : Pair.value (α := Bool) = 26 := rfl

class Result (α : Type) where
  value : Nat

instance [Choice α β] [a : Code β] [b : ∀ [Inhabited Unit], Code β] : Result α :=
  ⟨a.value + (@b ⟨()⟩).value⟩

example : Result.value (α := Unit) = 14 := rfl
example : Result.value (α := Bool) = 26 := rfl

open Lean Meta in
run_meta do
  let α ← mkFreshExprMVar (mkSort .one)
  let β ← mkFreshExprMVar (mkSort .one)
  α.mvarId!.assign β
  let type := mkApp (mkConst ``Code) α
  let goal ← mkFreshExprMVar type
  let saved ← saveState
  for (ty, hasInstance) in [(``Nat, true), (``Bool, false), (``String, true)] do
    saved.restore
    β.mvarId!.assign (mkConst ty)
    let expected := mkApp (mkConst ``Code) (mkConst ty)
    let node? ← SynthInstance.mkGeneratorNode? expected goal
    guard (node?.isSome == hasInstance)
    if let some node := node? then
      guard (node.resolvedType? == some expected)
      guard (node.mctx.eAssignment.find? α.mvarId! == some (mkConst ty))
    match ← trySynthInstance expected with
    | .some e =>
      guard hasInstance
      checkWithKernel e
    | .none => guard (!hasInstance)
    | .undef => throwError "unexpected stuck instance"
