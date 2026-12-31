/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Basic
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.DeriveProofs

/-! Relate binary primitives to the constants they implement. -/

namespace Lean.Kernel.VM.Refinement.Fusion
open Lean
open Soundness (Closed)

def BinaryAt (c : Context) (n : Name) (f : Value → Value → Value) (first second ty : ScalarType) :=
  ∀ ⦃s x y a b⦄, EnoughBytes c → Closed a → Closed b →
    (first.rep c).holds (x,s) a → (second.rep c).holds (y,s) b →
    (ty.rep c).holds (f x y,s) (bin n a b)

abbrev Binary (c : Context) (n : Name) (f : Value → Value → Value) (input ty : ScalarType) :=
  BinaryAt c n f input input ty

variable {c : Context} {n : Name} {f : Value → Value → Value} {ty : ScalarType}
  {p : Program} {Γ : List Slot} {i : Nat}

variable {s : Store} {a b : Spec.Term}

theorem applyOp {x y : Value} (op : NatPrimitive n ty) (impl : scalar? n = some (.binary f))
    (lim : EnoughBytes c) (lhs : (NatRep c).holds (x,s) a) (rhs : (NatRep c).holds (y,s) b) :
    (ty.rep c).holds (f x y,s) (bin n a b) := by
  rcases lhs with ⟨m,eq,hm,ha⟩ | ⟨why,eq⟩
  · change x = .nat m at eq
    subst x
    rcases rhs with ⟨k,eq,hk,hb⟩ | ⟨why,eq⟩
    · change y = .nat k at eq
      subst y
      exact op.sound lim impl hm hk ha hb s
    · change y = .stuck why at eq
      subst y
      cases op <;> cases impl <;> exact ScalarType.stuck _ _ _ `expectedNat _
  · change x = .stuck why at eq
    subst x
    cases op <;> cases impl <;> exact ScalarType.stuck _ _ _ `expectedNat _

theorem code {input second : ScalarType} {x y : Code} {l r : Expr} (cert : BinaryAt c n f input second ty)
    (bound : i < p.decls.size) (entry : Implements p.decls[i]!.op (.binary f))
    (left : DemandCode c p Γ x l input) (right : DemandCode c p Γ y r second) :
    NatCode c p Γ (.call i #[x,y]) (.app (.app (.const n []) l) r) ty := by
  apply NatCode.ofSucc
  intro env ρ lim slots depth s valid
  refine Realizes.binaryPrim valid bound entry (left.sound lim slots depth) (right.sound lim slots depth) ?_
  intro v u s₁ s₂ hv hu
  have good := cert lim (ρ.read_closed l) (ρ.read_closed r) (ScalarType.restate (ty := input) hv s₂) hu
  unfold binaryResult
  split
  · exact ty.stuck _ _ _ _
  · split
    · exact ty.stuck _ _ _ _
    · exact good

end Lean.Kernel.VM.Refinement.Fusion
