/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.ArrayOpsProofs

/-!
The specification stores an array as a constructor applied to a list. Relate
the list's spine to the VM's array, using the element representation for
each cell. The symbolic list reductions already work for arbitrary cells.
-/

namespace Lean.Kernel.VM.Refinement
open Lean
open Soundness (Closed Gives)
open ArrayOps (Spine)

abbrev Context.model (c : Context) : Model := ⟨c.env, c.limit⟩

variable {c : Context} {t : Spec.Term} {args : List Spec.Term} {v : Spec.Value}

theorem Returns.gives (h : Returns c t args v) :
    Gives (Soundness.call c.model t args) v := h.eventually

theorem Returns.of_gives (h : Gives (Soundness.call c.model t args) v) :
    Returns c t args v := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, hk k (Nat.le_refl _)⟩

def ArrayRep (P : ValueRep c) : ValueRep c :=
  Rep.ctor c ``Array.mk fun out ts =>
    ∃ (xs : Array Value) (t : Spec.Term), out.1 = .array xs ∧ ts = [t] ∧ Closed t ∧
      Spine c.model (fun x u => P.holds (x, out.2) u) xs.toList none t

end Lean.Kernel.VM.Refinement
