/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Semantics
import all Soundness
import Counterexample

/-! Check the interpretation of binders, levels, literals, recursor equations and projections. -/

open Lean.Semantics Lean.Semantics.SetTheory

variable {V : Type} [SetTheory V] (M : Lean.Name → List Nat → V)
  (φ : Lean.Name → Nat) (σ ρ : Nat → V)

example (u : Level) : Level.eval φ (.imax u .zero) = 0 := by
  simp [Level.eval]

example : Level.assign [`u, `v, `u] [1, 2, 3] `u = 1 := by simp [Level.assign]

example (a b : Expr) :
    Expr.eval M φ σ ρ (.letE (.sort .zero) a (.letE (.sort .zero) b (.bvar 1))) =
      Expr.eval M φ σ ρ a := rfl

example : Expr.eval M φ σ ρ (.lit (.natVal 1)) = app (M `Nat.succ []) (M `Nat.zero []) := rfl

example (s : String) : Expr.eval M φ σ ρ (.lit (.strVal s)) =
    app (app (M `String.ofByteArray []) (Expr.eval M φ σ ρ (.lit (.byteArrayVal s.toUTF8)))) pt :=
  rfl

example (x : Expr) : Expr.eval M φ σ ρ (.proj `Prod 0 x) =
    sfst (ssnd (Expr.eval M φ σ ρ x)) := rfl

example (cv : ConstantVal) (e : Expr) (h : IsModel V M (· = .defnInfo cv e))
    (us : List Nat) (hu : us.length = cv.levelParams.length) :
    M cv.name us = Expr.eval M (Level.assign cv.levelParams us) σ₀ ρ₀ e :=
  (h _ rfl us hu).2

private def nat : Expr := .const `Nat []
private def succ (i : Nat) : Expr := .app (.const `Nat.succ []) (.bvar i)
private def motive : Expr := .forallE nat (.sort (.param `u))
private def base : Expr := .app (.bvar 0) (.const `Nat.zero [])
private def step : Expr :=
  .forallE nat (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (succ 1)))
private def recVal : ConstantVal :=
  ⟨`Nat.rec, [`u], .forallE motive (.forallE base (.forallE step
    (.forallE nat (.app (.bvar 3) (.bvar 0)))))⟩

-- The successor rule quantifies the predecessor. Its induction hypothesis is not a field.
example (rhs : Expr) :
    iotaEqOf recVal 3 3 1 ⟨`Nat.succ, 1, rhs⟩ =
      some ⟨[motive, base, step, nat],
        Expr.mkAppN (.const `Nat.rec [.param `u]) [.bvar 3, .bvar 2, .bvar 1, succ 0],
        Expr.mkAppN rhs [.bvar 3, .bvar 2, .bvar 1, .bvar 0]⟩ := rfl

example (rl : RecRule) : iotaEqOf recVal 3 3 2 rl = none := rfl

private def eqTy (α a b : Nat) : Expr :=
  Expr.mkAppN (.const `Eq [.param `u]) [.bvar α, .bvar a, .bvar b]
private def refl (α a : Nat) : Expr :=
  Expr.mkAppN (.const `Eq.refl [.param `u]) [.bvar α, .bvar a]
private def eqMotive : Expr :=
  .forallE (.bvar 1) (.forallE (eqTy 2 1 0) (.sort (.param `v)))
private def eqMinor : Expr := .app (.app (.bvar 0) (.bvar 1)) (refl 2 1)
private def eqRec : ConstantVal :=
  ⟨`Eq.rec, [`v, `u], .forallE (.sort (.param `u)) (.forallE (.bvar 0)
    (.forallE eqMotive (.forallE eqMinor (.forallE (.bvar 3) (.forallE (eqTy 4 3 0)
      (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0)))))))⟩

-- The index of Eq.refl is the second parameter. It occurs in the minor premise
-- before the minor itself is bound, and in the equation after the minor is bound.
example (rhs : Expr) :
    iotaEqOf eqRec 5 4 0 ⟨`Eq.refl, 0, rhs⟩ =
      some ⟨[.sort (.param `u), .bvar 0, eqMotive, eqMinor],
        Expr.mkAppN (.const `Eq.rec [.param `v, .param `u])
          [.bvar 3, .bvar 2, .bvar 1, .bvar 0, .bvar 2, refl 3 2],
        Expr.mkAppN rhs [.bvar 3, .bvar 2, .bvar 1, .bvar 0]⟩ := rfl

-- Projection indices count fields, not parameters.
example (x y p : V) (ctor : V) (h : SpineOk ctor [p, x, y]) :
    SpineOk (app ctor p) [x, y] := h.2

example (f : V) : appList f [] = f := rfl
example (n : Nat) : field n (pt : V) = pt := field_pt n

example (x y p : V) (c : Lean.Name)
    (h : ProjectionLaw M ⟨`S, c, 0, 1, 2, 1⟩)
    (hs : SpineOk (M c []) [p, x, y])
    (hd : field 2 (appList (M c []) [p, x, y]) ≠ pt) :
    field 2 (appList (M c []) [p, x, y]) = y :=
  h [] [p] [x, y] rfl rfl rfl hs hd

/-- info: 'Soundness.evalBool_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Soundness.evalBool_sound

/-- info: 'Soundness.decision_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Soundness.decision_sound

/-- info: 'Soundness.nbe_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Soundness.nbe_sound

/-- info: '_private.Soundness.0.Soundness.cached_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Soundness.cached_sound
