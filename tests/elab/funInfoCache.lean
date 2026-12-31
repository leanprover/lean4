module

import Lean

/-!
Regression tests for `getFunInfo` caching across universe levels, transparency modes,
and changes to the set of classes.
-/

open Lean Meta

-- The codomain of `T → Nat` determines that it is not a proposition even when `U` is irreducible.
def U := Type
axiom T : U
abbrev F := (T → Nat) → Nat
axiom t : T → Nat
noncomputable def s : T → Nat := t
attribute [irreducible] U
axiom f : F

example : f t = f s := by rfl

/-- info: f t -/
#guard_msgs in
#reduce f t

-- At level zero, proof irrelevance makes `x` and `y` definitionally equal, so `Eq.rec`
-- reduces and exposes a fifth binder.
axiom transportArrow.{u} (α : Sort u) (x y : α) (h : x = y) :
    Eq.rec (motive := fun _ _ => Type) (Nat → Nat) h

/-- info: #[(4, #[0, 1, 2, 3]), (5, #[]), (5, #[])] -/
#guard_msgs in
#eval show MetaM _ from do
  let summary (info : FunInfo) := (info.getArity, info.resultDeps)
  let atType ← getFunInfo (mkConst ``transportArrow [.one])
  let atProp := mkConst ``transportArrow [.zero]
  return #[summary atType, summary (← getFunInfo atProp), summary (← getFunInfoNArgs atProp 5)]

@[irreducible] def HiddenArrow.{u} := Sort u → Nat
axiom hidden.{u} : HiddenArrow.{u}

/-- info: (0, 1, 0) -/
#guard_msgs in
#eval show MetaM _ from do
  let fn := mkConst ``hidden [← mkFreshLevelMVar]
  let ordinary ← getFunInfo fn
  let unfolded ← withTransparency .all <| getFunInfo fn
  let fresh ← getFunInfo (mkConst ``hidden [← mkFreshLevelMVar])
  return (ordinary.getArity, unfolded.getArity, fresh.getArity)

structure Late (α : Type u) where
  x : α

axiom testLate.{u} {α : Type u} {_ : Late α} : Nat

attribute [class] Late

/-- info: #[false, true] -/
#guard_msgs in
#eval show MetaM _ from do
  return (← getFunInfo (mkConst ``testLate [← mkFreshLevelMVar])).paramInfo.map (·.isInstance)

-- Unfolding the result annotation exposes a binder whose type has since become a class.
structure LateOut (α : Type u) (p : outParam (α → Prop)) where
  val : α

axiom wrapped.{u} {α : Type u} {p : α → Prop} :
    outParam ({_ : LateOut α p} → (x : α) → p x → Nat)

attribute [class] LateOut

/-- info: [(true, true, true), (true, true, true)] -/
#guard_msgs in
#eval show MetaM _ from do
  let fn := mkConst ``wrapped [← mkFreshLevelMVar]
  let flags (info : FunInfo) :=
    (info.paramInfo[1]!.higherOrderOutParam, info.paramInfo[2]!.isInstance,
      info.paramInfo[4]!.dependsOnHigherOrderOutParam)
  return [flags (← getFunInfo fn), flags (← getFunInfoNArgs fn 5)]

-- The projection is stuck, but its type reduces to Prop by proof irrelevance at level zero.
def sameVal {α : Sort u} (x : α) := x
theorem eqSameVal {α : Sort u} (x : α) : x = sameVal x := rfl

structure PredBox {α : Sort u} (x : α) where
  pred : Eq.rec (motive := fun _ _ => Type) Prop (eqSameVal x)

axiom usePred.{u} {α : Sort u} (x : α) (s : PredBox x) (_ : s.pred) : Nat
attribute [irreducible] sameVal

/-- info: (#[false, true, false, true], #[Lean.Meta.CongrArgKind.eq, Lean.Meta.CongrArgKind.cast]) -/
#guard_msgs in
#eval show MetaM _ from do
  -- Analyze the type with `sameVal` already irreducible, as in an importing module.
  let c ← getConstVal ``usePred
  addDecl <| .axiomDecl { c with name := `testPred, isUnsafe := false }
  enableRealizationsForConst `testPred
  let fn := mkConst `testPred [.zero]
  let info ← getFunInfo fn
  return (info.paramInfo.map (·.isProp), (← getCongrSimpKinds fn info).extract 2 4)
