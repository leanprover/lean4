/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.BRec
import all Lean.Kernel.VM.Refinement.BRecAccumulatorRules
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic

/-! The second projection of a history gives the history of the predecessor or tail. -/

namespace Lean.Kernel.VM.Refinement
open Lean Derive
open Soundness (Closed Gives fill run_ok)

theorem Observes.project {c : Context} {t u : Spec.Term} (h : Observes c t u) (n : Name) (i : Nat) :
    Reduces c (.proj n i t) (.proj n i u) := by
  intro args v ret
  obtain ⟨_|k,hk⟩ := ret
  · contradiction
  cases hu : Spec.eval c.env c.limit k u [] with
  | none => simp [Spec.eval,Spec.step,hu] at hk
  | some obj =>
    obtain ⟨l,hl⟩ := (h (show Returns c u [] obj from ⟨k,hu⟩)).eventually
    have eq := Spec.eval_mono _ _ (Nat.le_max_left k l) _ _ hu
    have more := Spec.eval_mono _ _ (Nat.succ_le_succ (Nat.le_max_left k l)) _ _ hk
    refine ⟨max k l+1,?_⟩
    simp only [Spec.eval,Spec.step,eq,hl _ (Nat.le_max_right k l)] at more ⊢
    exact more

theorem Reduces.project {c : Context} {t u : Spec.Term} (h : Reduces c t u) (n : Name) (i : Nat) :
    Reduces c (.proj n i t) (.proj n i u) := h.observes.project n i

namespace BRec.Accumulator
variable {c : Context} {go : Pattern} {m f : Spec.Term} {k : Nat}

def Previous (c : Context) (go : Pattern) (sch : Scheme := natural) : Prop :=
  ∃ data info, Derive.run c.env c.limit sch.full (.app go (.hole 2)) =
      some (.ctor ``PProd.mk [data,.app go (.hole 7)]) ∧
    c.env.find? ``PProd.mk = some (.ctorInfo info) ∧ info.induct = ``PProd

def previous? (c : Context) (go : Pattern) (sch : Scheme := natural) : Option (PLift (Previous c go sch)) := do
  match equation : Derive.run c.env c.limit sch.full (.app go (.hole 2)) with
  | some (.ctor ``PProd.mk [data,.app prev (.hole 7)]) =>
    match lookup : c.env.find? ``PProd.mk with
    | some (.ctorInfo info) =>
      if ok : prev = go ∧ info.induct = ``PProd then
        return ⟨data,info,by rw [equation,ok.1],lookup,ok.2⟩
      else none
    | _ => none
  | _ => none

theorem Previous.step (proof : Previous c go) (laws : Laws c go k) (hm : Closed m) (hf : Closed f)
    (i : Nat) : Reduces c (.proj ``PProd 1 (history go m f (.lit (.natVal (i+1)))))
      (history go m f (.lit (.natVal i))) := by
  obtain ⟨data,info,eq,lookup,ind⟩ := proof
  let n := Spec.Term.lit (.natVal (i+1))
  let j := Spec.Term.lit (.natVal i)
  let σ := input m f n j
  have obj : Returns c (history go m f n) []
      (.ctor ``PProd.mk [fill σ data, history go m f j]) := by
    have cl := input_closed hm hf (n := n) (by intro _ _; rfl) j (by intro _ _; rfl)
    have ret : Returns c n [] (.nat (i+1)) := ⟨1,rfl⟩
    have red := run_ok (ctx := c.model) (c := succ) (v := .ctor ``PProd.mk [fill σ data,.app (fill σ go) j]) cl (by
      intro x hx
      obtain rfl := List.mem_singleton.mp hx
      exact ⟨_,ret.gives,fun _ => rfl⟩) eq
    unfold history
    rw [← laws.start.filled m f n j]
    exact Returns.of_gives (red ⟨0,fun _ _ => rfl⟩)
  exact Reduces.proj obj lookup ind rfl

theorem Previous.tail {α t x xs : Spec.Term}
    (proof : Previous c go list) (laws : Laws c go k list) (hm : Closed m) (hf : Closed f)
    (ht : Closed t) (hα : Closed α) (hx : Closed x) (hxs : Closed xs)
    (ret : Returns c t [] (.ctor ``List.cons [x,xs])) :
    Reduces c (.proj ``PProd 1 (history go m f t α)) (history go m f xs α) := by
  obtain ⟨data,info,eq,lookup,ind⟩ := proof
  let σ := input m f t xs α x
  have obj : Returns c (history go m f t α) []
      (.ctor ``PProd.mk [fill σ data, history go m f xs α]) := by
    have cl := input_closed hm hf ht xs hxs α hα x hx
    have red := run_ok (ctx := c.model) (c := list.full)
      (v := .ctor ``PProd.mk [fill σ data,.app (fill σ go) xs]) cl (by
        intro z hz
        obtain rfl := List.mem_singleton.mp hz
        exact ⟨_,ret.gives,fun _ => rfl⟩) eq
    unfold history
    rw [← laws.start.filled m f t xs α x]
    exact Returns.of_gives (red ⟨0,fun _ _ => rfl⟩)
  exact Reduces.proj obj lookup ind rfl

theorem Previous.iterate (proof : Previous c go) (laws : Laws c go k) (hm : Closed m) (hf : Closed f)
    (i j : Nat) : Reduces c (earlier (history go m f (.lit (.natVal (j+i)))) i)
      (history go m f (.lit (.natVal j))) := by
  induction i generalizing j with
  | zero => exact .refl
  | succ i ih =>
    rw [earlier,show j + (i+1) = j+1+i by omega]
    exact ((ih (j+1)).project _ _).trans (proof.step laws hm hf j)

end BRec.Accumulator
end Lean.Kernel.VM.Refinement
