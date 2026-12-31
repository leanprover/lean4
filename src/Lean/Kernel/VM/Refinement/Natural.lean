/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.ArrayRead
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.IntegerEq
import all Lean.Kernel.VM.Refinement.Binary
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.ArrayDefault
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

/-! A comparison used as a decision returns a record with its proof field erased. -/

namespace Lean.Kernel.VM.Refinement.Natural
open Lean Derive
open Soundness (Closed slots slots_closed fill run_ok)

inductive Relation where
  | eq | aliasEq | le | lt

def Relation.key : Relation → Name
  | .eq => ``Nat.decEq
  | .aliasEq => ``instDecidableEqNat
  | .le => ``Nat.decLe
  | .lt => ``Nat.decLt

def relation? : Name → Option Relation
  | ``Nat.decEq => some .eq
  | ``instDecidableEqNat => some .aliasEq
  | ``Nat.decLt => some .lt
  | ``Nat.decLe => some .le
  | _ => none

def Relation.answer : Relation → Nat → Nat → Bool
  | .eq | .aliasEq => (· == ·)
  | .le => fun x y => x ≤ y
  | .lt => fun x y => x < y

def Relation.field : Relation → Pattern
  | .eq | .aliasEq => .app (.app (.const ``Nat.beq 0) (.hole 0)) (.hole 1)
  | .le => .app (.app (.const ``Nat.ble 0) (.hole 0)) (.hole 1)
  | .lt => .app (.app (.const ``Nat.ble 0) (.app (.const ``Nat.succ 0) (.hole 0))) (.hole 1)

def Relation.validate (r : Relation) (c : Context) :=
  match Derive.run c.env c.limit [] (.app (.app (.const r.key 0) (.hole 0)) (.hole 1)) with
  | some (.ctor ``Decidable.intro [f,pf]) => decide (f = r.field) && pf.bounded 0
  | _ => false

def Relation.compare (r : Relation) (v w : Value) :=
  match v,w with
  | .nat x, .nat y => Value.dec (r.answer x y)
  | _, _ => .stuck `expectedNat

theorem Relation.builtin (r : Relation) : builtin? r.key = some (.binary r.compare) := by
  cases r <;> rfl

variable {c : Context} {r : Relation} {s : Store} {t u : Spec.Term}

theorem Relation.ret (r : Relation) {x y : Nat} (limit : EnoughBytes c)
    (bound : Scalar.bounded x) (hx : Returns c t [] (.nat x)) (hy : Returns c u [] (.nat y)) :
    Returns c (fill (slots t u t u t) r.field) [] (boolHead (r.answer x y)) := by
  cases r with
  | eq | aliasEq => exact Returns.binary (op := fun a b => Spec.bool (a == b)) rfl hx hy rfl
  | le => exact Returns.binary (op := fun a b => Spec.bool (a ≤ b)) rfl hx hy rfl
  | lt =>
    have inc : Returns c (.app (.const ``Nat.succ 0) t) [] (.nat (x+1)) := by
      obtain ⟨k,hk⟩ := hx
      apply Returns.app
      refine ⟨k+1, ?_⟩
      simp [Spec.eval, Spec.step, Spec.constant, Spec.primitive?, hk, Spec.numeral,
        ArrayDefault.succBytes limit bound]
    exact Returns.binary (op := fun a b => Spec.bool (a ≤ b)) rfl inc hy rfl

theorem Relation.sound {x y : Nat} (ok : r.validate c) (limit : EnoughBytes c)
    (bound : Scalar.bounded x) (ct : Closed t) (cu : Closed u)
    (hx : Returns c t [] (.nat x)) (hy : Returns c u [] (.nat y)) :
    (Integer.decision.rep c).holds (.dec (r.answer x y), s) (bin r.key t u) := by
  have hc : ∀ i, Closed (slots t u t u t .stuck .stuck .stuck i) := slots_closed ct cu ct cu ct (by intro _ _; rfl) (by intro _ _; rfl)
  let σ := slots t u t u t
  unfold validate at ok
  split at ok
  · rename_i f pf view
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [ok.1] at view
    have obj : Returns c (bin r.key t u) [] (.ctor ``Decidable.intro [fill σ r.field,fill σ pf]) :=
      .of_gives (run_ok (ctx := c.model) (c := []) hc (by intro x h; cases h) view ⟨0,fun _ _ => rfl⟩)
    refine .inl ⟨#[.bool (r.answer x y),.erased], ?_, _, obj, ?_⟩
    · cases h : r.answer x y <;> rfl
    · exact .cons (Soundness.fill_closed hc (by cases r <;> rfl))
        (fun _ => .inl ⟨_,rfl,r.ret limit bound hx hy⟩)
        (.cons (Soundness.fill_closed hc ok.2) (fun _ => .inl rfl) .nil)
  · contradiction

theorem Relation.binary (checked : r.validate c) :
    Fusion.Binary c r.key r.compare .nat Integer.decision := by
  intro s v w t u limit ct cu hv hw
  rcases hv with ⟨i, e, bi, hi⟩ | ⟨r,e⟩
  · change v = .nat i at e
    subst v
    rcases hw with ⟨j, e, _, hj⟩ | ⟨r,e⟩
    · change w = .nat j at e
      subst w
      exact Relation.sound checked limit bi ct cu hi hj
    · change w = .stuck r at e
      subst w
      exact Integer.decision.stuck _ _ _ _
  · change v = .stuck r at e
    subst v
    exact Integer.decision.stuck _ _ _ _

end Lean.Kernel.VM.Refinement.Natural
