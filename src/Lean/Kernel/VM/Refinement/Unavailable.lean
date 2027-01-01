/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Call
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.StrictCall
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec

/-!
For a branch compiled to an unknown constant, the VM can only return a stuck
value. This includes calls with erased arguments whose body is such a constant.
-/

namespace Lean.Kernel.VM.Refinement
open Lean

def Unavailable (p : Program) (code : Code) :=
  ∀ (c : Context) (ty : ScalarType) (env : Array Value) (t : Spec.Term) (d : Nat) (s : Store),
    Produced p s.constants s.memo → Realizes (Remember p (ty.rep c)) s (eval p d env code) t

namespace Unavailable

variable {p : Program} {i : Nat}

theorem unknown (decl : ZeroArity p i) (op : p.decls[i]!.op = .unknown) :
    Unavailable p (.call i #[]) := by
  intro c ty env t d s valid
  refine Realizes.constant valid decl ?_ ty.independent
  intro k u prev
  rw [invoke.eq_def]
  cases k with
  | zero => exact fun live => False.elim (live rfl)
  | succ k =>
    intro _
    simp only [get_bind_eq, entry_eq p _ i decl.1, op]
    split <;> exact ⟨ty.stuck _ _ _ _,prev⟩

end Unavailable

end Lean.Kernel.VM.Refinement
