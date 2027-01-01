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
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec

import all Lean.Kernel.VM.Refinement.Substitution
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

/-! Record the constructors observed on a path through nested cases. -/

namespace Lean.Kernel.VM.Refinement.Cases
open Lean Derive

def drop (n : Nat) (ρ : Locals) : Locals :=
  ⟨fun i => ρ.subst (i+n), fun i => ρ.closed (i+n)⟩

def weaken (e : Expr) (n : Nat) : Option (Inline.Translation (drop n) 0 e 0) :=
  if zero : n = 0 then some ⟨e,fun ρ => by subst n; rfl⟩ else
  Inline.translate _ 0 (fun d i => some ⟨.bvar (d+(i+n)), fun ρ => by
    simp [Spec.read, show ¬(d+(i+n) < d) by omega, drop]⟩) e 0

def weakenAll (n : Nat) (args : List Expr) :
    Option {xs : List Expr // ∀ ρ : Locals, xs.map ρ.read = args.map (drop n ρ).read} :=
  match args with
  | [] => some ⟨[],fun _ => rfl⟩
  | a::args => do
    let x ← weaken a n
    let ⟨xs,rest⟩ ← weakenAll n args
    return ⟨x.expr::xs,fun ρ => by
      have eq : ρ.read x.expr = (drop n ρ).read a := x.valid ρ
      simp only [List.map_cons,eq,rest]⟩

variable {c : Context} {p : Program} {Γ : List Slot} {ts : FieldTypes} {env : Array Value}
  {vs : List Value} {us : List Spec.Term} {ρ : Locals}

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

open Soundness (fill) in
theorem fillApps (σ : Nat → Spec.Term) (f : Pattern) (ps : List Pattern) :
    fill σ (ps.foldl Pattern.app f) = apps (fill σ f) (ps.map (fill σ)) := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih => exact ih (.app f p)

end Lean.Kernel.VM.Refinement.Cases
