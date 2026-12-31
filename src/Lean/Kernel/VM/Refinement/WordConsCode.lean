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
import all Lean.Kernel.VM.Refinement.Word
import all Lean.Kernel.VM.Refinement.WordArithmetic
import all Lean.Kernel.VM.Refinement.Wrapper
import all Lean.Kernel.VM.Refinement.RangeRules
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Strict
import all Lean.Kernel.VM.Refinement.WordCons
import all Lean.Kernel.VM.Refinement.WordSliceCode
import all Lean.Kernel.VM.Run

/-! A computed leading bit may select either branch of BitVec.cons. -/

namespace Lean.Kernel.VM.Refinement.Word
open Lean Derive
open Soundness (Closed Gives fill holds slots slots_closed)

def consPrim (a b c : Value) :=
  match a, Scalar.asBool? b, c with
  | .nat w, some b, .nat x =>
    if w ≥ Scalar.maxBits then Value.stuck `scalarLimit else .nat (if b then (1 <<< w) ||| x else x)
  | _, _, _ => .stuck `BitVec.cons

def assumeBit (b : Bool) : Case := [⟨.call 2 [],boolName b,[]⟩]

theorem consCode {c : Context} {pr : Program} {Γ : List Slot} {i : Nat} {x y z : Code}
    {w a t : Expr} (ok : ∀ b, checkConsWith c (.hole 2) (assumeBit b) b)
    (link : StrictLink pr i consPrim)
    (len : NatCode c pr Γ x w .nat) (bit : NatCode c pr Γ y a .bool) (tail : NatCode c pr Γ z t ty) :
    NatCode c pr Γ (.call i #[x,y,z]) (.app (.app (.app (.const ``BitVec.cons []) w) a) t) ty := by
  apply NatCode.ofSucc
  intro env ρ limit bindings fuel s valid
  refine Realizes.strictTernary valid link
    (fun _ h => Realizes.demandOfEval (ty := .nat) h (len.ready limit bindings))
    (fun _ h => Realizes.demandOfEval (ty := .bool) h (bit.ready limit bindings))
    (fun _ h => Realizes.demandOfEval (ty := ty) h (tail.ready limit bindings)) ?_
  intro u v z s₁ s₂ s₃ hu hv hz
  rcases hu with ⟨n,eq,_,hw⟩|⟨why,eq⟩
  · change u = .nat n at eq
    subst u
    rcases hv with ⟨b,eq,hb⟩|⟨why,eq⟩
    · change v = .bool b at eq
      subst v
      rcases Slice.shape hz with ⟨k,rfl⟩|⟨_,rfl⟩
      · have cases : holds c.model (inst ρ w t a) (assumeBit b) := by
          intro z hz
          simp only [assumeBit, List.mem_singleton] at hz
          subst z
          exact ⟨_, hb.gives, fun _ => rfl⟩
        have direct : unaryResult (fun w => binaryResult (consPrim w) (.bool b) (.nat k)) (.nat n) =
            consPrim (.nat n) (.bool b) (.nat k) := by cases b <;> rfl
        rw [direct]
        by_cases small : n < Scalar.maxBits
        · have res := consWith_ok (ok b) cases (inst_closed ρ w t a) limit small hw hz
          have same : consPrim (.nat n) (.bool b) (.nat k) = Value.nat (prepend n b k) := by
            cases b <;> simp [consPrim,Scalar.asBool?,Value.bool,Nat.not_le_of_lt small,prepend]
          change (ty.rep c).holds (consPrim (.nat n) (.bool b) (.nat k),s₃) _
          rw [same]
          exact res
        · change (ty.rep c).holds (consPrim (.nat n) (.bool b) (.nat k),s₃) _
          have large := Nat.le_of_not_gt small
          cases b <;> simp [consPrim,Scalar.asBool?,Value.bool,large] <;> exact ty.stuck _ _ _ _
      · cases b <;> exact ty.stuck _ _ _ _
    · change v = .stuck why at eq
      subst v
      exact ty.stuck _ _ _ _
  · change u = .stuck why at eq
    subst u
    exact ty.stuck _ _ _ _

end Lean.Kernel.VM.Refinement.Word
