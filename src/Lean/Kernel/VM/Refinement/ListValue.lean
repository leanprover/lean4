/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.ArrayOpsProofs

/-! Materialized lists use the same source spine as the backing list of an array. -/

namespace Lean.Kernel.VM.Refinement
open Lean

def packList (vs : List Value) :=
  vs.foldr (fun x xs => Value.ctor ``List.cons 1 #[x,xs]) (.ctor ``List.nil 0 #[])

def ListRep {c : Context} (P : ValueRep c) : ValueRep c where
  holds result t := (∃ vs, result.1 = packList vs ∧ ∀ s,
      ArrayOps.Spine c.model (fun x u => P.holds (x,s) u) vs none t) ∨ ∃ e, result.1 = .stuck e
  expand _ _ _ red h := h.imp_left fun ⟨vs, eq, sp⟩ =>
    ⟨vs, eq, fun s => (sp s).lift fun _ h => (red (Returns.of_gives h)).gives⟩

/-- A chunk may end in an unsupported expression. Its prefix is still usable. -/
inductive Chunk.Layout : Value → List Value → Option Value → Prop where
  | nil : Layout (.ctor ``List.nil 0 #[]) [] none
  | blocked (why : Name) : Layout (.stuck why) [] (some (.stuck why))
  | cons {x xs v tail r} (head : v.consView = .ctor ``List.cons 1 #[x,tail])
      (suffix : Layout tail xs r) : Layout v (x::xs) r

theorem Chunk.Layout.plain (xs : List Value) : Layout (packList xs) xs none := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons rfl ih

def ChunkRep {c : Context} (P : ValueRep c) : ValueRep c where
  holds result t := (∃ vs rest, Chunk.Layout result.1 vs rest ∧ ∀ s,
      ArrayOps.Spine c.model (fun x u => P.holds (x,s) u) vs rest t) ∨ ∃ e, result.1 = .stuck e
  expand _ _ _ red h := h.imp_left fun ⟨vs,r,eq,sp⟩ =>
    ⟨vs,r,eq,fun s => (sp s).lift fun _ h => (red (Returns.of_gives h)).gives⟩

end Lean.Kernel.VM.Refinement
