/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCtor
import all Lean.Kernel.VM.Refinement.Closed
import all Lean.Kernel.VM.Spec

/-! Reduction of Eq.rec when comparing the endpoints produces no further obligations. -/

namespace Lean.Kernel.VM.Refinement.Transport
open Lean
variable {c : Context} {t u : Spec.Term}

def proofHead (env : Decls) (e : Expr) (k : Nat) :
    Option (PLift (∀ ρ : Locals, (ρ.read e).isProp env k)) :=
  match e with
  | .app f _ => proofHead env f (k+1)
  | .const n _ =>
    if h : Spec.propConst env n k then some ⟨fun _ => h⟩ else none
  | _ => none

def proofTransport (env : Decls) (α pf : Expr) :
    Option (PLift (∀ ρ : Locals, (ρ.read pf).isAppOfArity ``Eq.refl 2 ||
      (ρ.read α).isProp env 0)) :=
  match pf with
  | .app (.app (.const ``Eq.refl _) _) _ => some ⟨fun _ => by
    change ((``Eq.refl == ``Eq.refl) || _) = true
    simp⟩
  | pf => do
    let h ← proofHead env α 0
    return ⟨fun ρ => by simp [h.down ρ]⟩

theorem eqRecMinor {c : Context} {α a motive minor b pf : Spec.Term}
    (eq : Spec.hasEqRec c.env)
    (valid : pf.isAppOfArity ``Eq.refl 2 || α.isProp c.env 0) :
    Reduces c (apps (.const ``Eq.rec 2) [α,a,motive,minor,b,pf]) minor := by
  intro args z ret
  obtain ⟨k,hk⟩ := ret.eventually
  apply (Returns.apps_iff _).mpr
  refine ⟨k+1,?_⟩
  have prim : Spec.primitive? c.env c.limit ``Eq.rec 2 = some (Spec.eqRec c.env) := by
    simp [Spec.primitive?,eq]
  simp [Spec.eval,Spec.step,Spec.constant,prim,Spec.eqRec,guard,valid,hk k]

theorem applyMinor {α motive minor pf : Spec.Term} {us : List Spec.Term}
    (eq : Spec.hasEqRec c.env) :
    Reduces c (apps (apps (.const ``Eq.rec 2) [α,t,motive,minor,u,pf]) us)
      (apps (.const ``Eq.rec 2) [α,t,motive,apps minor us,u,pf]) := by
  intro args z ret
  have prim : Spec.primitive? c.env c.limit ``Eq.rec 2 = some (Spec.eqRec c.env) := by
    simp [Spec.primitive?,eq]
  obtain ⟨i,hi⟩ := ((Returns.apps_iff _).mp ret).eventually
  have value : Returns c (apps minor us) args z := by
    have h := hi (i+1) (Nat.le_succ _)
    simp [Spec.eval,Spec.step,Spec.constant,prim,Spec.eqRec,guard,bind,Option.bind] at h
    split at h <;> try contradiction
    exact ⟨_,h⟩
  obtain ⟨j,hj⟩ := ((Returns.apps_iff _).mp value).eventually
  let m := max i j
  have h := hi (m+1) (by unfold m; omega)
  apply (Returns.apps_iff _).mpr
  apply (Returns.apps_iff _).mpr
  refine ⟨m+1,?_⟩
  simp [Spec.eval,Spec.step,Spec.constant,prim,Spec.eqRec,guard,bind,Option.bind] at h ⊢
  split at h <;> first | contradiction | simp_all only [hj m (Nat.le_max_right _ _)]

theorem reduce {α motive minor pf : Spec.Term} {v w : Spec.Value}
    (eq : Spec.hasEqRec c.env)
    (left : Returns c t [] v) (right : Returns c u [] w)
    (same : Spec.compareHead c.env v w = some ([],[])) :
    Reduces c (apps (.const ``Eq.rec 2) [α,t,motive,minor,u,pf]) minor := by
  intro args z ret
  obtain ⟨i,hi⟩ := left.eventually
  obtain ⟨j,hj⟩ := right.eventually
  obtain ⟨k,hk⟩ := ret.eventually
  let m := max (max i j) k
  have data : Spec.sameData c.env (Spec.eval c.env c.limit m) Spec.maxDataChecks [t] [u] := by
    rw [show Spec.maxDataChecks = 16777215 + 1 from rfl, Spec.sameData,
      hi m (by unfold m; omega), hj m (by unfold m; omega)]
    simp [same,Spec.sameData]
  apply (Returns.apps_iff _).mpr
  refine ⟨m + 1,?_⟩
  have prim : Spec.primitive? c.env c.limit ``Eq.rec 2 = some (Spec.eqRec c.env) := by
    simp [Spec.primitive?,eq]
  simp [Spec.eval,Spec.step,Spec.constant,prim,Spec.eqRec,guard,data,hk m (Nat.le_max_right _ _)]

theorem beqTrue {t u : Spec.Term}
    (ret : Returns c (bin ``Nat.beq t u) [] (boolHead true)) :
    ∃ k, Returns c t [] (.nat k) ∧ Returns c u [] (.nat k) := by
  obtain ⟨_|d,h⟩ := ret.unapp.unapp
  · contradiction
  change Spec.binary (fun a b => Spec.bool (a == b)) (Spec.eval c.env c.limit d) [t,u] = _ at h
  simp only [Spec.binary] at h
  cases left : Spec.eval c.env c.limit d t [] with
  | none => rw [left] at h; contradiction
  | some x =>
    rw [left] at h
    cases x <;> try contradiction
    rename_i a
    cases right : Spec.eval c.env c.limit d u [] with
    | none => rw [right] at h; contradiction
    | some y =>
      rw [right] at h
      cases y <;> try contradiction
      rename_i b
      by_cases eq : a = b
      · subst b
        exact ⟨a,⟨d,left⟩,⟨d,right⟩⟩
      · simp [eq, Spec.bool, boolHead] at h

end Lean.Kernel.VM.Refinement.Transport
