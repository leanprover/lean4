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
import all Lean.Kernel.VM.Refinement.ForallFin
import all Lean.Kernel.VM.Refinement.StrictCall
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Basic
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Refinement.Callback
import all Lean.Kernel.VM.Refinement.RangeRun
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Refinement.Call
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.Refinement.FinFoldr
import all Lean.Kernel.VM.Refinement.FinFoldrRun
import all Lean.Kernel.VM.Refinement.FinFoldl

/-! Check the direction, index type and accumulator representation of a fold. -/

namespace Lean.Kernel.VM.Refinement
open Lean

theorem NatCode.indexFold {rev : Bool} {c : Context} {p : Program} {Γ : List Slot} {i : Nat}
    {x fn init : Code} {e f z target : Expr} {idx ty : ScalarType}
    (ok : ∀ (ρ : Locals), EnoughBytes c → ∀ n, Scalar.bounded n → Returns c (ρ.read e) [] (.nat n) →
      FinFoldr.Steps c idx (ρ.read f) rev 0 n (ρ.read z) (ρ.read target))
    (bound : i < p.decls.size)
    (arity : p.decls[i]!.arity = 4)
    (op : p.decls[i]!.op = .body (.fold rev (.var 1) (.var 2) (.var 3)))
    (length : NatCode c p Γ x e .nat)
    (update : Callback c p Γ fn f (FinFoldr.inputs rev idx ty) ty)
    (initial : NatCode c p Γ init z ty) :
    NatCode c p Γ (.call i #[.erased,x,fn,init]) target ty := by
  apply NatCode.ofSucc
  intro env ρ limit slots d s valid
  refine Realizes.evalBody bound op (by omega) ?_
  apply Arguments.erased (s := debit s) c valid .empty
  intro t prev strict
  apply Arguments.scalar (length.ready limit slots) prev strict
  intro v t after strict hv
  refine Arguments.cons (R := Remember p (CallbackRep c p (FinFoldr.inputs rev idx ty) ty))
    (term := ρ.read f) ?_ ?_
  · intro s' d eq
    exact update.sound limit slots d s' (by
      change Produced p s'.toMemory.constants s'.toMemory.memo
      rw [eq]
      exact after)
  intro fn u hf
  apply Arguments.scalar (initial.ready limit slots) hf.2 (strict.push hf.1.1)
  intro acc w valid _ ha
  refine Arguments.nil ⟨arity.symm,?_⟩
  intro k
  exact FinFoldr.evalSteps (ok ρ limit) (ρ.read_closed z)
    (ScalarType.restate hv (countCall w i)) hf.1 (ScalarType.restate ha (countCall w i)) (by
      rw [countCall_constants, countCall_memo]; exact valid)

end Lean.Kernel.VM.Refinement
