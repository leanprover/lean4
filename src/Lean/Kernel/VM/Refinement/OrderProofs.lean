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
import all Lean.Kernel.VM.Refinement.NatCtor
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.Integer
import all Lean.Kernel.VM.Refinement.Decision
import all Lean.Kernel.VM.Refinement.DefinitionCheck
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

import all Lean.Kernel.VM.Refinement.IntegerEq

import all Lean.Kernel.VM.Refinement.Order

/-! Bounds for the natural number fields of signed integers. -/

namespace Lean.Kernel.VM.Refinement.Integer.Order
open Lean
variable {c : Context} {t : Spec.Term} {x k : Nat}

def cap := 2 ^ Scalar.maxBits

-- Allow the left operand of a strict test to reach the cap after adding one.
attribute [local irreducible] cap

theorem numeral (limit : EnoughBytes c) (bound : k ≤ cap) :
    Spec.numeral c.limit k = some (.nat k) := by
  have lg : k.log2 ≤ Scalar.maxBits := by
    by_cases zero : k = 0
    · simp [zero]
    apply Nat.le_of_lt_succ
    apply (Nat.log2_lt zero).2
    apply Nat.lt_of_le_of_lt bound
    unfold cap
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _)
  apply ite_eq_left
  unfold Spec.numBytes
  have lo : 2 ≤ Scalar.maxBits := by decide
  unfold EnoughBytes at limit
  split <;> omega
theorem succ (limit : EnoughBytes c) (h : Returns c t [] (.nat x)) (hx : x < cap) :
    Returns c (.app (.const ``Nat.succ 0) t) [] (.nat (x+1)) := by
  obtain ⟨k, hk⟩ := h.eventually
  apply Returns.app
  refine ⟨k+1, ?_⟩
  simp [Spec.eval, Spec.step, Spec.constant, Spec.primitive?, hk,
    numeral limit (k := x+1) hx]

def lit (i : Nat) := Spec.Term.lit (.natVal i)

def answer (strict : Bool) (i j : Int) := if strict then decide (i < j) else decide (i ≤ j)

theorem field_bound {i : Int} (h : Scalar.bounded i.natAbs) : intField i < cap := by
  unfold cap
  apply Nat.lt_of_le_of_lt _ ((bounded_iff _).1 h)
  cases i <;> simp [intField, Int.natAbs]

end Lean.Kernel.VM.Refinement.Integer.Order
