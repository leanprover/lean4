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
import all Lean.Kernel.VM.Refinement.Log2
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar

/-! The integer logarithm primitive implements the division loop in the definition of Nat.log2. -/

namespace Lean.Kernel.VM.Refinement
open Lean

theorem NatCode.log2 {c : Context} {p : Program} {Γ : List Slot} {i : Nat}
    {x : Code} {e : Expr} (ok : Log2.check c) (bound : i < p.decls.size)
    (impl : Implements p.decls[i]!.op (Scalar.unary fun n => .nat n.log2))
    (arg : NatCode c p Γ x e .nat) :
    NatCode c p Γ (.call i #[x]) (.app (.const ``Nat.log2 []) e) .nat := by
  apply NatCode.ofSucc
  intro env ρ limit bindings d s valid
  refine Realizes.unaryPrim valid bound impl
    (fun _ h => Realizes.demandOfEval (ty := .nat) h (arg.ready limit bindings)) ?_
  intro v s' hv
  rcases hv with ⟨n, he, small, ret⟩ | ⟨why, he⟩
  · change v = .nat n at he
    subst v
    exact .inl ⟨n.log2, rfl, bounded_of_le small (Nat.log2_le_self n),
      Log2.sound ok limit (ρ.read_closed e) ret small⟩
  · change v = .stuck why at he
    subst v
    exact .inr ⟨why, rfl⟩

end Lean.Kernel.VM.Refinement
