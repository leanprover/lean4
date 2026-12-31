/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.StrictCall
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec

/-! A frozen program contains the blocks executed during a completed run.
An absent block exhausts fuel if reached, so it admits any postcondition. -/

namespace Lean.Kernel.VM.Refinement
open Lean

variable {c : Context} {p : Program} {s : Store} {i k mask : Nat}
  {e : Expr} {Γ : List Slot} {ty : ScalarType}

theorem Produced.realize (h : Produced p s.constants s.memo) :
    Produced p (Lean.Kernel.VM.realize p i k e s).2.constants (Lean.Kernel.VM.realize p i k e s).2.memo := by
  obtain ⟨⟨state, consts, heap, memo, reads, forces, calls⟩, left⟩ := s
  simp only [Lean.Kernel.VM.realize, Id.run] at *
  split <;> exact h

/-- A loaded block can appear between two instructions of one pattern match. -/
def Resumes (c : Context) (p : Program) (x y : Code) :=
  ∀ {env ty t}, Ready c p env y ty t → Ready c p env x ty t

theorem Realizes.block {body : Code} {P : ValueRep c} {t : Spec.Term} {env : Array Value}
    (frozen : p.state.frozen = true) (entry : p.state.blocks[i]? = some body)
    (ready : ∀ d s, Produced p s.constants s.memo → Realizes (Remember p P) s (eval p d env body) t) :
    ∀ d s, Produced p s.constants s.memo → Realizes (Remember p P) s (eval p d env (.block i mask)) t := by
  intro d s valid
  cases d with
  | zero =>
    rw [eval.eq_def]
    exact fun h => False.elim (h rfl)
  | succ d =>
    rw [eval.eq_def]
    apply Realizes.tick
    intro live
    simp only [bind_eq, readBlock, lookupBlock, frozen, ite_true, entry] at live ⊢
    exact ready d (debit s) valid live

theorem Resumes.block {body : Code} (frozen : p.state.frozen = true)
    (entry : p.state.blocks[i]? = some body) : Resumes c p (.block i mask) body :=
  fun ready => Realizes.block frozen entry ready

def resume (c : Context) (p : Program) (x : Code) : Option {y : Code // Resumes c p x y} :=
  match x with
  | .block i _ => do
    if frozen : p.state.frozen then
      match entry : p.state.blocks[i]? with
      | some body => return ⟨body,Resumes.block frozen entry⟩
      | none => none
    else none
  | y => some ⟨y,fun ready => ready⟩

theorem NatCode.block {body : Code} (frozen : p.state.frozen = true)
    (entry : p.state.blocks[i]? = some body) (code : NatCode c p Γ body e ty) :
    NatCode c p Γ (.block i mask) e ty :=
  ⟨fun limit slots => Resumes.block frozen entry (code.sound limit slots)⟩

theorem NatCode.cold (frozen : p.state.frozen = true)
    (entry : p.state.blocks[i]? = none) : NatCode c p Γ (.block i mask) e ty := by
  apply NatCode.ofSucc
  intro env ρ bytes slots d s valid
  rw [eval.eq_def]
  apply Realizes.tick
  intro live
  simp only [bind_eq, readBlock, lookupBlock, frozen, ite_true, entry] at live
  exact False.elim (live rfl)

end Lean.Kernel.VM.Refinement
