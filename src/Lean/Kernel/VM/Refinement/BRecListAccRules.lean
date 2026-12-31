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
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

/-! The two list cases of the recursor applied to additional arguments. -/

namespace Lean.Kernel.VM.Refinement.BRec.Accumulator
open Lean Derive
open Soundness (Closed Gives fill run_ok)

variable {c : Context} {go : Pattern} {m f n α : Spec.Term} {us : List Spec.Term} {k : Nat}

theorem Laws.nil (r : Laws c go k list) (b : Bool) (hm : Closed m) (hf : Closed f) (hn : Closed n)
    (hu : ∀ t ∈ us, Closed t) (len : us.length = k) (hα : Closed α)
    (ret : Returns c n [] (.ctor ``List.nil [])) :
    Observes c (apps (recur go b m f n list α) us)
      (apps (.app (.app f (.app (.const ``List.nil 1) α)) (.const ``PUnit.unit 1)) us) := by
  obtain ⟨pat,rules,eq⟩ := r.rules b m f n .stuck len α
  rw [eq]
  intro v hv
  refine Returns.of_gives (run_ok (assignClosed (input_closed hm hf hn (a := α) (ha := hα)) hu) ?_ rules.base ?_)
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨_,ret.gives,fun _ => rfl⟩
  · have result := (Returns.apps_iff us).mp hv
    rw [List.append_nil] at result
    change Gives (Soundness.call c.model f (.app (.const ``List.nil 1) α :: .const ``PUnit.unit 1 ::
      (extra k).map (fill (assign (input m f n .stuck α) us)))) v
    rw [assigned _ len]
    exact result.unapp.unapp.gives

theorem Laws.cons {x xs : Spec.Term} (r : Laws c go k list) (b : Bool)
    (hm : Closed m) (hf : Closed f) (hn : Closed n) (hu : ∀ t ∈ us, Closed t) (len : us.length = k)
    (hα : Closed α) (hx : Closed x) (hxs : Closed xs)
    (ret : Returns c n [] (.ctor ``List.cons [x,xs])) :
    Observes c (apps (recur go b m f n list α) us)
      (apps (.app (.app f (.app (.app (.app (.const ``List.cons 1) α) x) xs))
        (history go m f xs α)) us) := by
  obtain ⟨pat,rules,eq⟩ := r.rules b m f n xs len α x
  rw [eq]
  intro v hv
  refine Returns.of_gives (run_ok (assignClosed (input_closed hm hf hn xs hxs α hα x hx) hu) ?_ rules.step ?_)
  · intro y hy
    obtain rfl := List.mem_singleton.mp hy
    exact ⟨_,ret.gives,fun _ => rfl⟩
  · have result := (Returns.apps_iff us).mp hv
    rw [List.append_nil] at result
    let σ := assign (input m f n xs α x) us
    change Gives (Soundness.call c.model f (.app (.app (.app (.const ``List.cons 1) α) x) xs ::
      .app (fill σ go) xs :: (extra k).map (fill σ))) v
    unfold σ
    rw [r.filled,assigned _ len]
    exact result.unapp.unapp.gives

end Lean.Kernel.VM.Refinement.BRec.Accumulator
