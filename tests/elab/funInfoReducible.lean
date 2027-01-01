module

import Lean
import all Lean.Meta.FunInfo

/-!
Test generic `FunInfo` caching through reducible definitions, including aliases for classes,
function types and results whose arity depends on the universe.
-/

open Lean Meta

class DepLike (F : Type) (α : Type) (β : α → Type) where
  app : F → (a : α) → β a

abbrev Like F α β := DepLike F α fun _ => β
axiom applyLike {F α β : Type} [Like F α β] (f : F) (a : α) : β
axiom checkEq.{u} {α : Sort u} [DecidableEq α] (a b : α) : Bool

run_meta do
  let some g := (← mkGenericFunInfo? ``applyLike none).val? | throwError "expected generic Like"
  guard g.info.paramInfo[3]!.isInstance

run_meta do
  let some g := (← mkGenericFunInfo? ``checkEq none).val? | throwError "expected generic DecidableEq"
  guard g.info.paramInfo[1]!.isDecInst
  for u in [Level.zero, .one] do
    let info ← getFunInfo (mkConst ``checkEq [u])
    guard (info.paramInfo.map (·.isProp) == #[false, false, u.isZero, u.isZero])

structure Late (α : Sort u) where
  a : α

abbrev Wrap (α : Sort u) := Late α
@[reducible] def Alias (α : Sort u) := Wrap α
abbrev Arrow (α : Sort u) := {_ : Alias α} → α → Nat
axiom wrapped.{u} (α : Sort u) : Arrow α

run_meta do
  let some g := (← mkGenericFunInfo? ``wrapped none).val? | throwError "expected generic Arrow"
  guard (g.nonClasses.contains ``Late)
  guard (g.info.getArity == 3)
  guard ((← g.instantiate [.zero]).paramInfo[2]!.isProp)
  let some g := (← mkGenericFunInfo? ``wrapped (some 2)).val? | throwError "expected bounded entry"
  guard (g.nonClasses.contains ``Late)
  guard (g.info.getArity == 2)
  let some g := (← mkGenericFunInfo? ``wrapped (some 1)).val? | throwError "expected bounded entry"
  guard g.nonClasses.isEmpty
  guard (g.info.resultDeps == #[0])

attribute [class] Late

run_meta do
  let info ← getFunInfo (mkConst ``wrapped [← mkFreshLevelMVar])
  guard info.paramInfo[1]!.isInstance

def Ordinary (α : Type) := List α
axiom ordinary (α : Type) (xs : Ordinary α) : Nat

abbrev Transport {α : Sort u} {x y : α} (h : x = y) :=
  Eq.rec (motive := fun _ _ => Type) (Nat → Nat) h
axiom transportArrow.{u} (α : Sort u) (x y : α) (h : x = y) : Transport h
axiom transportArg.{u} (α : Sort u) (x y : α) (h : x = y) (f : Transport h) : Nat

run_meta do
  guard (← mkGenericFunInfo? ``ordinary none).val?.isNone
  guard (← mkGenericFunInfo? ``transportArg none).val?.isNone
  guard (← mkGenericFunInfo? ``transportArrow none).val?.isNone
  guard (← mkGenericFunInfo? ``transportArrow (some 4)).val?.isSome
  guard ((← getFunInfo (mkConst ``transportArrow [.one])).getArity == 4)
  guard ((← getFunInfo (mkConst ``transportArrow [.zero])).getArity == 5)
