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
import all Lean.Kernel.VM.Refinement.Word
import all Lean.Kernel.VM.Refinement.WordArithmetic
import all Lean.Kernel.VM.Refinement.Wrapper
import all Lean.Kernel.VM.Refinement.Strict
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Refinement.WordSlice
import all Lean.Kernel.VM.Refinement.WordSliceCode
import all Lean.Kernel.VM.Refinement.BitTest
import all Lean.Kernel.VM.Refinement.Ternary

import all Lean.Kernel.VM.Refinement.SignedDiv

/-! Connect the signed division and remainder primitives to their four sign branches. -/
namespace Lean.Kernel.VM.Refinement.Word.SignedDiv
open Lean

def divide (rem : Bool) : Value → Value → Value → Value
  | .nat n, .nat x, .nat y =>
    if n ≤ Scalar.maxBits then Scalar.signedDiv rem n x y else .stuck `scalarLimit
  | _,_,_ => .stuck `expectedNat

theorem Rules.code {c : Context} {pr : Program} {Γ : List Slot} {i : Nat} {x y z : Code}
    {w a b : Expr} {rem : Bool} (ok : Rules c rem) (link : StrictLink pr i (divide rem))
    (len : NatCode c pr Γ x w .nat) (lhs : NatCode c pr Γ y a ty) (rhs : NatCode c pr Γ z b ty) :
    NatCode c pr Γ (.call i #[x,y,z]) (.app (.app (.app (.const (name rem) []) w) a) b) ty := by
  apply NatCode.ofSucc
  intro env ρ limit bindings fuel s valid
  refine Realizes.strictTernary valid link
    (fun _ h => Realizes.demandOfEval (ty := .nat) h (len.ready limit bindings))
    (fun _ h => Realizes.demandOfEval (ty := ty) h (lhs.ready limit bindings))
    (fun _ h => Realizes.demandOfEval (ty := ty) h (rhs.ready limit bindings)) ?_
  intro u v t s₁ s₂ s₃ hu hv ht
  rcases hu with ⟨n,eq,fit,len⟩|⟨why,eq⟩
  · change u = .nat n at eq
    subst u
    rcases Slice.shape hv with ⟨m,rfl⟩|⟨_,rfl⟩
    · rcases Slice.shape ht with ⟨j,rfl⟩|⟨_,rfl⟩
      · change (ty.rep c).holds (divide rem (.nat n) (.nat m) (.nat j),s₃) _
        rw [divide]
        split
        · exact ok.eval limit (ρ.read_closed w) (ρ.read_closed a) (ρ.read_closed b) fit ‹_› len
            (ScalarType.restate hv s₃) ht
        · exact ty.stuck _ _ _ _
      · exact ty.stuck _ _ _ _
    · exact ty.stuck _ _ _ _
  · change u = .stuck why at eq
    subst u
    exact ty.stuck _ _ _ _

end Lean.Kernel.VM.Refinement.Word.SignedDiv
