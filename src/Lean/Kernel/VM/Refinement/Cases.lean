/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Definition
import all Lean.Kernel.VM.Refinement.Record
import all Lean.Kernel.VM.Refinement.Callback
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec

import all Lean.Kernel.VM.Refinement.Substitution
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

/-! Record the constructors observed on a path through nested cases. -/

namespace Lean.Kernel.VM.Refinement.Cases
open Lean Derive

structure Seen where
  slot : Nat
  name : Name
  fields : List Nat
  deriving DecidableEq, BEq, Hashable

-- Nat constructors are represented by literals in the specification.
def Exposes (c : Context) (t : Spec.Term) (n : Name) (fields : List Spec.Term) :=
  ∃ v, Returns c t [] v ∧ ∀ ind, Soundness.shape ind v = some (n, fields)

theorem Exposes.ctor {c : Context} {t : Spec.Term} {n : Name} {fields : List Spec.Term}
    (h : Returns c t [] (.ctor n fields)) : Exposes c t n fields := ⟨_,h,fun _ => rfl⟩

def Known (c : Context) (ρ : Locals) (obs : List Seen) : Prop :=
  ∀ z ∈ obs, Exposes c (ρ.subst z.slot) z.name (z.fields.map ρ.subst)

def Seen.lift (n : Nat) (z : Seen) : Seen :=
  ⟨z.slot+n,z.name,z.fields.map (·+n)⟩

def enter (obs : List Seen) (i : Nat) (name : Name) (k : Nat) :=
  Seen.mk (i+k) name (List.range k).reverse :: obs.map (Seen.lift k)

def drop (n : Nat) (ρ : Locals) : Locals :=
  ⟨fun i => ρ.subst (i+n), fun i => ρ.closed (i+n)⟩

def weaken (e : Expr) (n : Nat) : Option (Inline.Translation (drop n) 0 e 0) :=
  if zero : n = 0 then some ⟨e,fun ρ => by subst n; rfl⟩ else
  Inline.translate _ 0 (fun d i => some ⟨.bvar (d+(i+n)), fun ρ => by
    simp [Spec.read, show ¬(d+(i+n) < d) by omega, drop]⟩) e 0

variable {c : Context} {p : Program} {Γ : List Slot} {ts : FieldTypes} {env : Array Value}
  {vs : List Value} {us : List Spec.Term} {ρ σ : Locals} {obs : List Seen} {i k : Nat} {n : Name}

theorem pushWith {methods : Bool} (allow : methods → c.program = some p) (s : Store)
    (slots : Slots c p Γ env ρ) (items : RecordFields c (ts.reps c) vs us) :
    ∃ σ, Slots c p (frame Γ ts methods) (env ++ vs.toArray) σ ∧ drop (count ts) σ = ρ ∧
      (List.range (count ts)).reverse.map σ.subst = us := by
  induction vs generalizing Γ env ρ ts us with
  | nil =>
    cases ts <;> cases items
    exact ⟨ρ, by simpa [frame] using slots, rfl, rfl⟩
  | cons v vs ih =>
    cases ts with
    | nil => cases items
    | cons ty ts =>
      cases items with
      | @cons _ _ _ t _ _ closed head tail =>
        obtain ⟨σ, next, prev, fields⟩ := ih (slots.pushTerm (s := s) closed (head _)) tail
        refine ⟨σ, ?_, ?_, ?_⟩
        · rw [List.toArray_cons, ← Array.append_assoc]
          exact next
        · have hd : drop 1 (drop (count ts) σ) = drop (count ts + 1) σ := by
            simp [drop, Nat.add_assoc, Nat.add_comm 1]
          rw [count, ← hd, prev]
          rfl
        · have hs : σ.subst (count ts) = t := by
            simpa [drop, Locals.push, Soundness.push] using congrArg (fun ρ => ρ.subst 0) prev
          simp [count,List.range_succ,fields,hs]
    | method args out ts =>
      cases items with
      | @cons _ _ _ t _ _ closed value tail =>
        let slot : Slot := if methods then .method args out else .ignored
        have pushed : Slots c p (slot :: Γ) (env.push v) (ρ.push t closed) := by
          unfold slot
          split
          · rename_i h
            exact slots.pushParameter closed rfl (Callback.ofField (allow h) (value s))
          · exact slots.pushParameter (s := s) closed rfl trivial
        obtain ⟨σ, next, prev, fields⟩ := ih pushed tail
        refine ⟨σ, ?_, ?_, ?_⟩
        · rw [List.toArray_cons, ← Array.append_assoc]
          exact next
        · have hd : drop 1 (drop (count ts) σ) = drop (count ts + 1) σ := by
            simp [drop, Nat.add_assoc, Nat.add_comm 1]
          rw [count, ← hd, prev]
          rfl
        · have hs : σ.subst (count ts) = t := by
            simpa [drop, Locals.push, Soundness.push] using congrArg (fun ρ => ρ.subst 0) prev
          simp [count,List.range_succ,fields,hs]

    | saturated args ty ts =>
      cases items with
      | @cons _ _ _ t _ _ closed value tail =>
        let slot : Slot := if methods then .saturated args ty else .ignored
        have pushed : Slots c p (slot :: Γ) (env.push v) (ρ.push t closed) := by
          unfold slot
          split
          · rename_i h
            exact slots.pushParameter closed rfl ((value s).2 p (allow h))
          · exact slots.pushParameter (s := s) closed rfl trivial
        obtain ⟨σ, next, prev, fields⟩ := ih pushed tail
        refine ⟨σ, ?_, ?_, ?_⟩
        · rw [List.toArray_cons, ← Array.append_assoc]
          exact next
        · have hd : drop 1 (drop (count ts) σ) = drop (count ts + 1) σ := by
            simp [drop, Nat.add_assoc, Nat.add_comm 1]
          rw [count, ← hd, prev]
          rfl
        · have hs : σ.subst (count ts) = t := by
            simpa [drop, Locals.push, Soundness.push] using congrArg (fun ρ => ρ.subst 0) prev
          simp [count,List.range_succ,fields,hs]

theorem push (s : Store) (slots : Slots c p Γ env ρ) (items : RecordFields c (ts.reps c) vs us) :
    ∃ σ, Slots c p (frame Γ ts) (env ++ vs.toArray) σ ∧ drop (count ts) σ = ρ ∧
      (List.range (count ts)).reverse.map σ.subst = us := by
  exact pushWith (methods := false) (by simp) s slots items

theorem observe {fields : List Spec.Term} (old : Known c ρ obs)
    (h : Exposes c (ρ.subst i) n fields) (shift : drop k σ = ρ)
    (values : (List.range k).reverse.map σ.subst = fields) :
    Known c σ (enter obs i n k) := by
  subst ρ
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · simpa only [values, drop] using h
  · obtain ⟨z,hmem,rfl⟩ := List.mem_map.mp hz
    simpa [Seen.lift,List.map_map,Function.comp_def,drop] using old z hmem

theorem specialize {Γ : List Slot} {p : Program} {c : Context} {i : Nat} {env ρ} {s : Store} {a : ScalarType}
    (slots : Slots c p Γ env ρ) (lt : i < Γ.length)
    (value : (a.rep c).holds (env[Γ.length - 1 - i]!, s) (ρ.subst i)) :
    Slots c p (Γ.set i (.value a)) env ρ := by
  refine ⟨by simpa using slots.size,?_,?_,?_⟩
  · intro j slot h s
    rw [List.length_set]
    by_cases eq : i = j
    · subst j
      rw [List.getElem?_set_self lt] at h
      cases h
      exact ScalarType.restate value _
    rw [List.getElem?_set_ne eq] at h
    exact slots.valid _ _ h _
  · intro j id moves ty h
    by_cases eq : i = j
    · subst j
      rw [List.getElem?_set_self lt] at h
      cases h
    rw [List.getElem?_set_ne eq] at h
    exact slots.recursive _ _ _ _ h
  · intro j id dst src acc ty h
    by_cases eq : i = j
    · subst j
      rw [List.getElem?_set_self lt] at h
      cases h
    rw [List.getElem?_set_ne eq] at h
    exact slots.loop _ _ _ _ _ _ h

open Soundness (fill) in
theorem fillApps (σ : Nat → Spec.Term) (f : Pattern) (ps : List Pattern) :
    fill σ (ps.foldl Pattern.app f) = apps (fill σ f) (ps.map (fill σ)) := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih => exact ih (.app f p)

end Lean.Kernel.VM.Refinement.Cases
