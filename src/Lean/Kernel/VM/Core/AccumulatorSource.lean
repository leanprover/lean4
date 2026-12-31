/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.AccumulatorMethod
import all Lean.Kernel.VM.Core.HistoryProofs
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Cases
import all Lean.Kernel.VM.Refinement.Substitution
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCtor
import all Lean.Kernel.VM.Refinement.Literal
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

/-! The source equations for any number of changing arguments. -/

namespace Lean.Kernel.VM.Core.Accumulator
open Lean Refinement Derive History
open Soundness (Closed slots slots_closed run_ok holds)

def emptyTerm (ρ : Locals) : Kind → Spec.Term
  | .nat => .const ``Nat.zero 0
  | .list α _ _ => .app (.const ``List.nil 1) (ρ.read α)

def parent (n : Nat) (σ : Locals) := Cases.drop 1 (Cases.drop n σ)

def Updates (c : Refinement.Context) (f b : Expr) (n : Nat) : Kind → Prop
  | .nat => ∀ (σ : Locals) (i : Nat), EnoughBytes c → Scalar.bounded (i+1) →
      Observes c (apps (.app (.app ((parent n σ).read f)
        (.app (.const ``Nat.succ 0) (.lit (.natVal i)))) (σ.subst n)) (values n σ))
        ((σ.push (.lit (.natVal i)) (fun _ _ => rfl)).read b)
  | .list α _ _ => ∀ (σ : Locals) (x t : Spec.Term) (cx : Closed x) (ct : Closed t),
      Observes c (apps (.app (.app ((parent n σ).read f)
        (.app (.app (.app (.const ``List.cons 1) ((parent n σ).read α)) x) t)) (σ.subst n)) (values n σ))
        (((σ.push x cx).push t ct).read b)

structure Step (env : Decls) (k : Kind) (f : Expr) (n : Nat) where
  start : Expr
  body : Expr
  rules : Rules env
  init : ∀ σ : Locals, Observes (context env)
    (apps (.app (.app ((parent n σ).read f) (emptyTerm (parent n σ) k)) (σ.subst n)) (values n σ))
    (σ.read start)
  update : Updates (context env) f body n k

def natMethod (env : Decls) (f : Expr) (n : Nat) (rules : Rules env := {})
    (selectMinor := true) : Option (Step env .nat f n) := do
  let ⟨rules,a,init⟩ ← arm selectMinor env .nat false n f (.const ``Nat.zero []) rules
  let ⟨rules,b,step⟩ ← arm selectMinor env .nat true n f (.app (.const ``Nat.succ []) (.bvar 0)) rules
  return ⟨a,b,rules,by
    intro σ
    exact init σ ⟨.nat 0,⟨1,rfl⟩,fun _ => rfl⟩,by
    intro σ i limit bound
    let τ := σ.push (.lit (.natVal i)) (fun _ _ => rfl)
    have ret : Returns (context env) (.lit (.natVal i)) [] (.nat i) := ⟨1,rfl⟩
    exact step τ ⟨_,ret.succ limit bound,fun _ => rfl⟩⟩

structure NilMethod (env : Decls) (α f : Expr) (n : Nat) where
  valid : Packed.checkList (context env)
  start : Expr
  rules : Rules env
  init : ∀ σ : Locals, Observes (context env)
    (apps (.app (.app ((parent n σ).read f) (.app (.const ``List.nil 1) ((parent n σ).read α)))
      (σ.subst n)) (values n σ)) (σ.read start)

def listStart (env : Decls) (α f : Expr) (elem : MethodResult) (packed : Bool)
    (level : Level) (n : Nat) (rules : Rules env) (selectMinor : Bool) : Option (NilMethod env α f n) := do
  let a₀ ← Cases.weaken α (1+n)
  let ⟨rules,a,init⟩ ← arm selectMinor env (.list α elem packed) false n f
    (.app (.const ``List.nil [level]) a₀.expr) rules
  if ok : Packed.checkList (context env) then
    return ⟨ok,a,rules,by
      simp only [Packed.checkList, Bool.and_eq_true, decide_eq_true_eq] at ok
      intro σ
      have et : σ.read a₀.expr = (parent n σ).read α := by
        rw [show σ.read a₀.expr = (Cases.drop (1+n) σ).read α from a₀.valid σ]
        simp only [parent,Cases.drop,Nat.add_assoc]
      have ret : Returns (context env) (.app (.const ``List.nil 1) (σ.read a₀.expr)) [] (.ctor ``List.nil []) :=
        .of_gives (run_ok (ctx := (context env).model) (c := []) (σ := fun _ => σ.read a₀.expr)
          (fun _ => σ.read_closed _) (by simp [holds]) ok.1 ⟨0,fun _ _ => rfl⟩)
      rw [← et]
      exact init σ ⟨_,ret,fun _ => rfl⟩⟩
  else none

def listMethod (env : Decls) (α f : Expr) (elem : MethodResult) (packed : Bool)
    (level : Level) (n : Nat) (rules : Rules env := {}) (selectMinor := true) :
    Option (Step env (.list α elem packed) f n) := do
  let k := Kind.list α elem packed
  let ⟨ok,a,rules,init⟩ ← listStart env α f elem packed level n rules selectMinor
  let a₁ ← Cases.weaken α (1+n+2)
  let ⟨rules,b,step⟩ ← arm selectMinor env k true n f
    (.app (.app (.app (.const ``List.cons [level]) a₁.expr) (.bvar 1)) (.bvar 0)) rules
  return ⟨a,b,rules,init,by
    simp only [Packed.checkList, Bool.and_eq_true, decide_eq_true_eq] at ok
    intro τ x t cx ct
    let σ := (τ.push x cx).push t ct
    have et : σ.read a₁.expr = (parent n τ).read α := by
      rw [show σ.read a₁.expr = (Cases.drop (1+n+2) σ).read α from a₁.valid σ]
      simp only [parent,Cases.drop,Nat.add_assoc,σ,Locals.push,Soundness.push]
      rfl
    have ret : Returns (context env) (.app (.app (.app (.const ``List.cons 1) (σ.read a₁.expr)) x) t)
        [] (.ctor ``List.cons [x,t]) :=
      .of_gives (run_ok (ctx := (context env).model) (c := []) (Packed.closed σ a₁.expr (.bvar 1) (.bvar 0))
        (by simp [holds]) ok.2 ⟨0,fun _ _ => rfl⟩)
    rw [← et]
    exact step σ ⟨_,ret,fun _ => rfl⟩⟩

end Lean.Kernel.VM.Core.Accumulator
