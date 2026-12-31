/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import Init.Grind
import all Lean.Kernel.VM.Closed
import all Lean.Kernel.VM.Spec

/-! A successful comparison preserves the specification term. -/

namespace Lean.Kernel.VM.Closed
open Lean

def Agree (x y : Expr) := ∀ d ρ, Spec.read x d ρ = Spec.read y d ρ

theorem literal_eq {a b : Literal} (h : literal a b) : a = b := by
  cases a <;> cases b <;> simp_all [literal]

theorem raw_agree {x y : Expr} (h : raw x y) : Agree x y := by
  induction x generalizing y <;> cases y <;> intro depth ρ <;>
    simp only [raw, sameArity_eq, Bool.and_eq_true, beq_iff_eq, Spec.read] at h ⊢ <;>
    first | contradiction | rfl | skip
  case bvar => rw [h]
  case const => rw [h.1, h.2]
  case lit => rw [literal_eq h]
  all_goals simp_all [Agree] <;> grind

theorem same_agree {x y : Expr} (h : same x y) : Agree x y :=
  raw_agree (by rwa [← same_eq])

end Lean.Kernel.VM.Closed
