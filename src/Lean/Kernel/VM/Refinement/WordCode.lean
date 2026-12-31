/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Refinement.Word
import all Lean.Kernel.VM.Refinement.WordArithmetic
import all Lean.Kernel.VM.Refinement.Ternary
import all Lean.Kernel.VM.Refinement.Unsigned
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.DeriveProofs

/-! BitVec conversion, bitwise operations and unsigned division. -/

namespace Lean.Kernel.VM.Refinement
open Lean
open Soundness (slots slots_closed)

theorem NatCode.ofNatBV {c : Context} {p : Program} {Γ : List Slot} {i : Nat}
    {x y : Code} {a b : Expr} (ok : Word.checkNat c)
    (bound : i < p.decls.size) (impl : Implements p.decls[i]!.op (Scalar.binary Scalar.bits))
    (width : NatCode c p Γ x a .nat) (arg : NatCode c p Γ y b .nat) :
    NatCode c p Γ (.call i #[x,y]) (.app (.app (.const ``BitVec.ofNat []) a) b) Word.ty := by
  apply NatCode.ofSucc
  intro env ρ limit bindings d s valid
  refine Realizes.binaryPrim valid bound impl
    (fun _ h => Realizes.demandOfEval (ty := .nat) h (width.ready limit bindings))
    (fun _ h => Realizes.demandOfEval (ty := .nat) h (arg.ready limit bindings)) ?_
  intro v u s₁ s₂ hv hu
  rcases hv with ⟨w, he, _, hw⟩ | ⟨why, he⟩
  · change v = .nat w at he
    subst v
    rcases hu with ⟨n, he, bound, hn⟩ | ⟨why, he⟩
    · change u = .nat n at he
      subst u
      have ha := ρ.read_closed a
      exact Word.ofNat limit ok (slots_closed ha (ρ.read_closed b) ha ha ha ha ha) hw hn bound
    · change u = .stuck why at he
      subst u
      exact Word.ty.stuck _ _ _ _
  · change v = .stuck why at he
    subst v
    exact Word.ty.stuck _ _ _ _

namespace Unsigned
open Derive

def plain? (key : Name) : Option {op : Plain // builtin? key = some (.ternary 6 (fun _ => op.apply))} :=
  match key with
  | ``BitVec.and => some ⟨.land,rfl⟩
  | ``BitVec.or => some ⟨.lor,rfl⟩
  | ``BitVec.xor => some ⟨.xor,rfl⟩
  | ``BitVec.udiv => some ⟨.div,rfl⟩
  | ``BitVec.umod => some ⟨.mod,rfl⟩
  | _ => none

theorem codePlain {op : Plain} {c : Context} {p : Program} {Γ : List Slot} {i : Nat}
    {x y : Code} {args : Array Code} {e a b : Expr} {pat : Pattern}
    (shape : InstanceOf e a b pat) (ok : op.check c [Wrapper.bv,Wrapper.fin] pat)
    (link : PairLink p i op.apply x y args) (lhs : NatCode c p Γ x a Word.ty) (rhs : NatCode c p Γ y b Word.ty) :
    NatCode c p Γ (.call i args) e Word.ty := by
  apply NatCode.ofSucc
  intro env ρ limit bindings d s valid
  refine Realizes.pair valid link
    (fun _ h => Realizes.demandOfEval (ty := Word.ty) h (lhs.ready limit bindings))
    (fun _ h => Realizes.demandOfEval (ty := Word.ty) h (rhs.ready limit bindings)) ?_
  intro v u s₁ s₂ hv hu
  by_cases dead : ∃ r, v = .stuck r
  · obtain ⟨r,rfl⟩ := dead
    exact Word.ty.stuck _ _ _ _
  by_cases dead' : ∃ r, u = .stuck r
  · obtain ⟨r,rfl⟩ := dead'
    cases v <;> exact Word.ty.stuck _ _ _ _
  obtain ⟨σ, cl, hx, hy, he⟩ := shape ρ
  rw [← hx] at hv
  rw [← hy] at hu
  rw [he]
  exact Plain.sound ok limit cl hv hu (fun r hr => dead ⟨r, hr⟩) (fun r hr => dead' ⟨r, hr⟩)

end Unsigned
end Lean.Kernel.VM.Refinement
