/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.ArrayOpsProofs

/-!
A materialized array can contain materialized arrays. The representation
is independent of the store if its element representation is. The size
bound ensures that `Array.size` always returns a representable natural.
-/

namespace Lean.Kernel.VM.Refinement
open Lean

variable {c : Context} {P : ValueRep c}

def StoredArrayRep (P : ValueRep c) : ValueRep c where
  holds x t :=
    (∃ vs : Array Value, x.1 = .array vs ∧ vs.size ≤ maxItems ∧
      (ArrayRep P).holds (.array vs, x.2) t) ∨ ∃ reason, x.1 = .stuck reason
  expand _ _ _ red h := h.imp_left fun ⟨vs, eq, bound, hv⟩ =>
    ⟨vs, eq, bound, (ArrayRep P).expand red hv⟩

theorem spineIndependent (indep : Independent P) {xs : List Value} {tail : Option Value}
    {s : Store} {t : Spec.Term}
    (spine : ArrayOps.Spine c.model (fun x u => P.holds (x,s) u) xs tail t) (s' : Store) :
    ArrayOps.Spine c.model (fun x u => P.holds (x,s') u) xs tail t := by
  induction spine with
  | more hx red => exact .more (indep hx _) red
  | nil hn => exact .nil hn
  | cons hx hc ht h _ ih => exact .cons (indep hx _) hc ht h ih

theorem arrayIndependent (indep : Independent P) : Independent (ArrayRep P) := by
  intro v s t h s'
  obtain ⟨ts, ret, xs, u, eq, shape, closed, spine⟩ := h
  refine ⟨ts, ret, xs, u, eq, shape, closed, ?_⟩
  exact spineIndependent indep spine s'

theorem storedIndependent (indep : Independent P) : Independent (StoredArrayRep P) := by
  intro v s t h s'
  exact h.imp_left fun ⟨xs, eq, bound, hv⟩ => ⟨xs, eq, bound, arrayIndependent indep hv _⟩

end Lean.Kernel.VM.Refinement
