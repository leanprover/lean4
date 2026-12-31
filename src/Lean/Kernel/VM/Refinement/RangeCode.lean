/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.IntegerEq
import all Lean.Kernel.VM.Refinement.ForallFin
import all Lean.Kernel.VM.Refinement.RangeScan
import all Lean.Kernel.VM.Refinement.RangeRules
import all Lean.Kernel.VM.Refinement.StrictCall
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Basic
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Refinement.Callback
import all Lean.Kernel.VM.Refinement.Cases
import all Lean.Kernel.VM.Refinement.RangeRun
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Refinement.Call
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.DeriveProofs

/-! Relate range instructions to the original bounded quantifiers. -/

namespace Lean.Kernel.VM.Refinement
open Lean

abbrev ForallRule (c : Context) (p : Program) (name : Name) (mode : RangeMode) (ty : FieldTypes) : Prop :=
  ∀ {σ : Nat → Spec.Term} {v f : Value} {s : Store} {d : Nat}, EnoughBytes c →
      (∀ j, Soundness.Closed (σ j)) → (NatRep c).holds (v,s) (σ 0) →
      (CallbackRep c p ty Integer.decision).holds (f,s) (σ 2) → Produced p s.constants s.memo →
      Realizes (Remember p (Integer.decision.rep c)) s
        (eval p d #[v,.erased,f] (.all mode (.var 0) (.var 2)))
        (.app (.app (.app (.const name 0) (σ 0)) (σ 1)) (σ 2))

theorem NatCode.forallDecision {c : Context} {p : Program} {Γ : List Slot} {i : Nat}
    {x fn : Code} {e prop inst : Expr} {ty : FieldTypes} {name : Name} {mode : RangeMode}
    (ok : ForallRule c p name mode ty)
    (bound : i < p.decls.size)
    (arity : p.decls[i]!.arity = 3)
    (op : p.decls[i]!.op = .body (.all mode (.var 0) (.var 2)))
    (length : NatCode c p Γ x e .nat)
    (predicate : Callback c p Γ fn inst ty Integer.decision) :
    NatCode c p Γ (.call i #[x,.erased,fn])
      (.app (.app (.app (.const name []) e) prop) inst) Integer.decision := by
  apply NatCode.ofSucc
  intro env ρ limit slots d s valid
  refine Realizes.evalBody bound op (by omega) ?_
  apply Arguments.scalar (s := debit s) (length.ready limit slots) valid Strict.empty
  intro v t after strict hv
  apply Arguments.erased c after strict
  intro w prev _
  refine Arguments.cons (R := Remember p (CallbackRep c p ty Integer.decision))
    (term := ρ.read inst) ?_ ?_
  · intro s' d eq
    exact predicate.sound limit slots d s' (by
      change Produced p s'.toMemory.constants s'.toMemory.memo
      rw [eq]
      exact prev)
  intro f u hf
  refine Arguments.nil ⟨arity.symm,?_⟩
  intro k
  let σ := Soundness.slots (ρ.read e) (ρ.read prop) (ρ.read inst) .stuck .stuck .stuck .stuck
  have cl : ∀ i, Soundness.Closed (σ i) := Soundness.slots_closed
    (ρ.read_closed e) (ρ.read_closed prop) (ρ.read_closed inst)
    (by intro _ _; rfl) (by intro _ _; rfl) (by intro _ _; rfl) (by intro _ _; rfl)
  exact ok limit cl (ScalarType.restate (ty := .nat) hv (countCall u i)) hf.1 (by
    rw [countCall_constants, countCall_memo]; exact hf.2)

theorem NatCode.allLT {c : Context} {p : Program} {Γ : List Slot} {i : Nat}
    {x fn : Code} {e f : Expr} {halt : Bool} (ok : ForallFin.Loop c halt) (bound : i < p.decls.size)
    (arity : p.decls[i]!.arity = 2)
    (op : p.decls[i]!.op = .body (.all (ForallFin.natMode halt) (.var 0) (.var 1)))
    (length : NatCode c p Γ x e .nat)
    (predicate : Callback c p Γ fn f ForallFin.natArgs .bool) :
    NatCode c p Γ (.call i #[x,fn]) (.app (.app (.const (Ranges.source halt) []) e) f) .bool := by
  apply NatCode.ofSucc
  intro env ρ limit slots d s valid
  refine Realizes.evalBody bound op (by omega) ?_
  apply Arguments.scalar (s := debit s) (length.ready limit slots) valid Strict.empty
  intro v t after strict hv
  refine Arguments.cons (R := Remember p (CallbackRep c p ForallFin.natArgs .bool))
    (term := ρ.read f) ?_ ?_
  · intro s' d eq
    exact predicate.sound limit slots d s' (by
      change Produced p s'.toMemory.constants s'.toMemory.memo
      rw [eq]
      exact after)
  intro fn u hf
  refine Arguments.nil ⟨arity.symm,?_⟩
  intro k
  exact ok.allLT limit (ρ.read_closed e) (ρ.read_closed f)
    (ScalarType.restate (ty := .nat) hv (countCall u i)) hf.1 (by
      rw [countCall_constants, countCall_memo]; exact hf.2)

end Lean.Kernel.VM.Refinement
