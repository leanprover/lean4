/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Soundness
meta import Soundness.Basic
import all Soundness.Basic
import all Soundness.Constant
meta import Lean
meta import Lean.Kernel.Nbe
meta import Semantics
import all Lean.Kernel.Nbe.Spec
public import Counterexample.Bool
meta import Counterexample.Bool
import all Lean.Declaration
import all Init.Prelude

/-!
# Projection reduction in two models

The kernel and `Spec.evalBool` reduce `(Box.mk true).b` to `true`.
In `Projection.witness` the same expression denotes `false`. The model
satisfies `IsModel` for all eight constants, including both recursors.

`counterexample` extends any model in which `Bool` has distinct constructors
and the four `Box` names are fresh. `fails` uses the explicit model of `Bool`.

`bad_model` rules out the counterexample under `ReductionModel`. `good_model`
constructs such a model. `projection_sound` applies the general soundness theorem.
`projection_eq_rec` compares the projection with elimination by `Box.rec`.
-/

@[expose] public section

open Soundness (translate)

namespace Projection
open Lean.Kernel.Nbe Lean.Semantics Lean.Semantics.SetTheory

universe u
variable {V : Type u} [SetTheory V]

def input : Lean.Expr :=
  .proj ``Box 0 (.app (.const ``Box.mk []) (.const ``Bool.true []))

def mkInfo : Lean.ConstructorVal :=
  ⟨⟨``Box.mk, [], .forallE `b (.const ``Bool []) (.const ``Box []) .default⟩, ``Box, 0, 0, 1, false⟩

def trueInfo : Lean.ConstructorVal :=
  ⟨⟨``Bool.true, [], .const ``Bool []⟩, ``Bool, 1, 0, 0, false⟩

def lookup : Decls :=
  .custom (fun n =>
    if n == ``Box.mk then some (.ctorInfo mkInfo)
    else if n == ``Bool.true then some (.ctorInfo trueInfo)
    else none) 0 0

example : (Box.mk true).b = true := rfl
example (b : Bool) : (Box.mk b).b = Box.rec (motive := fun _ => Bool) (fun x => x) (.mk b) := rfl

private theorem compute :
    Spec.observe (Spec.eval lookup 134217728 6 (Spec.term input) []) = .true := by rfl'

-- The closedness flags use the opaque `Expr.mkData` and `Expr.mkAppData`.
-- Check them at runtime and prove the evaluation itself by reduction.
#guard !(input.hasLooseBVars || input.hasFVar || input.hasMVar)
#guard Spec.evalBool lookup input 6 == .true

theorem answer (h : (input.hasLooseBVars || input.hasFVar || input.hasMVar) = false) :
    Spec.evalBool lookup input 6 = .true := by
  unfold Spec.evalBool
  rw [h]
  exact compute

theorem counterexample (M : Model V) {C : ConstantInfo → Prop} (h : IsModel V M C)
    (fr : ∀ c, C c → fresh c) (hb : C boolDecl) (hf : C falseDecl) (ht : C trueDecl)
    (hne : M ``Bool.false [] ≠ M ``Bool.true [])
    (closed : (input.hasLooseBVars || input.hasFVar || input.hasMVar) = false) :
    IsModel V (extend M) (fun c => C c ∨ decls c) ∧
    Spec.evalBool lookup input 6 = .true ∧
    ∀ φ, Expr.eval (extend M) φ σ₀ ρ₀ inputE = extend M ``Bool.false [] ∧
      Expr.eval (extend M) φ σ₀ ρ₀ inputE ≠ extend M ``Bool.true [] := by
  refine ⟨extend_model M h fr hb hf, answer closed, fun φ => ?_⟩
  rw [input_false M (h _ ht [] rfl).1 φ]
  exact ⟨rfl, hne⟩

theorem translated : translate input = some inputE := by rfl'

theorem fails (closed : (input.hasLooseBVars || input.hasFVar || input.hasMVar) = false) :
    ∃ (M : Model V) (E : Expr), IsModel V M (fun c => boolDecls c ∨ decls c) ∧
      translate input = some E ∧ Spec.evalBool lookup input 6 = .true ∧
      ∀ φ, Expr.eval M φ σ₀ ρ₀ E = M ``Bool.false [] ∧ Expr.eval M φ σ₀ ρ₀ E ≠ M ``Bool.true [] := by
  obtain ⟨N, hN, hx⟩ := witness (V := V)
  exact ⟨N, inputE, hN, translated, answer closed, hx⟩

def scope : Soundness.Scope where
  decl n k := (n = ``Box.mk ∨ n = ``Bool.true) ∧ k = 0
  proj n i := n = ``Box ∧ i = 0

private theorem booleans (b : Bool) : Soundness.Layout lookup (Soundness.tag b) 0 0 0 := by
  refine ⟨fun _ _ => ⟨rfl, rfl⟩, ?_⟩
  intro c hc
  cases b
  · have h : Soundness.lookup lookup ``Bool.false = none := by rfl'
    rw [show Soundness.tag false = ``Bool.false from rfl, h] at hc
    contradiction
  · have h : Soundness.lookup lookup ``Bool.true = some (.ctorInfo trueInfo) := by rfl'
    rw [show Soundness.tag true = ``Bool.true from rfl, h] at hc
    cases hc
    exact ⟨rfl, rfl, rfl⟩

theorem agreement {M : Model V} (ok : ReductionModel M constants table) :
    Soundness.Agreement scope lookup M constants table := by
  refine ⟨ok, ?_, ?_, .inl (.inl rfl), fun b => ⟨?_, booleans b⟩, ?_⟩
  · rintro n i c d ⟨rfl, rfl⟩ hd _ hlt
    dsimp only [Soundness.lookup, lookup, Decls.find?] at hd
    split at hd
    · next h =>
      have := eq_of_beq h
      subst c
      cases hd
      rfl
    · split at hd
      · cases hd
        exact (Nat.not_lt_zero 0 hlt).elim
      · contradiction
  · constructor <;> intro hp <;> simp [scope] at hp
  · cases b
    · exact .inl (.inr (.inl rfl))
    · exact .inl (.inr (.inr (.inl rfl)))
  · rintro n us ⟨hn, hu⟩
    rw [List.length_eq_zero_iff.mp hu]
    rcases hn with rfl | rfl
    · apply Soundness.Entry.ordinary (by intro limit; rfl')
      have h : Soundness.lookup lookup ``Box.mk = some (.ctorInfo mkInfo) := by rfl'
      rw [h]
      apply Soundness.Stored.ctorInfo
      constructor
      · intro b hb
        cases b <;> contradiction
      · intro c hc
        rw [h] at hc
        cases hc
        exact ⟨rfl, rfl, rfl⟩
    · apply Soundness.Entry.ordinary (by intro limit; rfl')
      rw [show Soundness.lookup lookup ``Bool.true = some (.ctorInfo trueInfo) by rfl']
      exact .ctorInfo (booleans true)

/-- The general theorem applies to the kernel expression with no assumption
about its denotation other than what follows from the declarations. -/
theorem projection_sound {M : Model V} (ok : ReductionModel M constants table)
    (φ : Lean.Name → Nat) {b : Bool} {fuel limit : Nat}
    (h : Spec.evalBool lookup input fuel limit = Soundness.bit b) :
    Expr.eval M φ σ₀ ρ₀ inputE = M (Soundness.tag b) [] := by
  have ht : M ``Bool.true [] ∈ˢ M ``Bool [] := (ok.model _ (.inl (.inr (.inr (.inl rfl)))) [] rfl).1
  obtain ⟨ha, hm⟩ := box_typed ok.model ht
  exact Soundness.evalBool_sound (agreement ok) translated
    ⟨⟨rfl, rfl⟩, ⟨.inl rfl, rfl⟩, ⟨.inr rfl, rfl⟩, ha⟩ hm h

theorem good_answer (φ : Lean.Name → Nat)
    (closed : (input.hasLooseBVars || input.hasFVar || input.hasMVar) = false) :
    Expr.eval (install base id) φ σ₀ ρ₀ inputE = base ``Bool.true [] (V := V) :=
  projection_sound (V := V) good_model φ (b := true) (answer closed)

/-- info: 'Projection.projection_eq_rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms projection_eq_rec

/-- info: 'Projection.good_answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms good_answer

/-- info: 'Projection.bad_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bad_model

/-- info: 'Projection.witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms witness

/-- info: 'Projection.fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fails

end Projection

open Lean.Semantics Projection Lean.Kernel.Nbe

deriving instance BEq for Lean.Semantics.Level, Literal, Expr, ConstantVal, RecRule, ConstantInfo

private def extract (c : Lean.ConstantInfo) : Option ConstantInfo := do
  let cv : ConstantVal := ⟨c.name, c.levelParams, ← translate c.type⟩
  match c with
  | .defnInfo d => return .defnInfo cv (← translate d.value)
  | .recInfo r =>
    let rs ← r.rules.mapM fun t => do
      return (⟨t.ctor, t.nfields, ← translate t.rhs⟩ : RecRule)
    return .recInfo cv r.getMajorIdx r.getFirstIndexIdx rs
  | .inductInfo _ | .ctorInfo _ => return .statement cv
  | _ => none

run_meta do
  -- Check exactly the eight constants of the witness in an empty kernel environment.
  let mut k := (← Lean.mkEmptyEnvironment).toKernelEnv
  for n in [``Bool, ``Box] do
    let .inductInfo d ← Lean.getConstInfo n | throwError "expected an inductive"
    let ctors ← d.ctors.mapM fun c => do
      return (⟨c, (← Lean.getConstInfo c).type⟩ : Lean.Constructor)
    let ind : Lean.InductiveType :=
      ⟨d.name, d.type, ctors, d.isImpredicative, d.isK, d.hasProjections, d.hasEta, d.hasLargeElim⟩
    let .ok k' := k.addDeclCore 0 1000 (.inductDecl [] 0 [ind] false) none
      | throwError "kernel rejected {n}"
    k := k'
  let .defnInfo proj ← Lean.getConstInfo ``Box.b | throwError "projection expected"
  let .ok k' := k.addDeclCore 0 1000 (.defnDecl proj) none | throwError "kernel rejected Box.b"
  let env := Lean.Environment.ofKernelEnv k'
  unless env.constants.fold (fun i _ _ => i + 1) 0 == 8 do throwError "expected 8 constants"
  let motive := Lean.mkLambda `x .default (.const ``Box []) (.const ``Bool [])
  let minor := Lean.mkLambda `b .default (.const ``Bool []) (.bvar 0)
  for b in [true, false] do
    let x := Lean.mkApp (.const ``Box.mk []) (.const (Soundness.tag b) [])
    let recApp := Lean.mkApp3 (.const ``Box.rec [.succ .zero]) motive minor x
    for e in [Lean.Expr.proj ``Box 0 x, Lean.mkApp (.const ``Box.b []) x, recApp] do
      let .ok ty := Lean.Kernel.check env {} e | throwError "kernel rejected {e}"
      let .ok ty := Lean.Kernel.whnf env {} ty | throwError "could not reduce the type of {e}"
      unless ty.isConstOf ``Bool do throwError "wrong type for {e}"
      let .ok v := Lean.Kernel.whnf env {} e | throwError "kernel whnf failed"
      unless v.isConstOf (Soundness.tag b) do throwError "wrong kernel normal form for {e}"
      unless Spec.evalBool env.toKernelEnv e 32 == Soundness.bit b do
        throwError "wrong spec result for {e}"
      unless Lean.Kernel.Nbe.evalBool env.toKernelEnv e == Soundness.bit b do
        throwError "wrong NbE result for {e}"
  for c in [boolDecl, falseDecl, trueDecl, boolRecDecl, boxDecl, ctorDecl, recDecl, projDecl] do
    let some d := k'.find? c.name | throwError "absent {c.name}"
    unless extract d == some c do throwError "declaration mismatch {c.name}"
    if let some (.ctorInfo cc) := lookup.find? c.name then
      let .ctorInfo dd := d | throwError "constructor expected"
      unless cc == dd do throwError "wrong lookup {c.name}"
