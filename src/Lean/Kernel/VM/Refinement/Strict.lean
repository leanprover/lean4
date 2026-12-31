/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec

/-! Strict ternary primitives. -/

namespace Lean.Kernel.VM.Refinement
open Lean

variable {c : Context} {P Q R S : ValueRep c} {p : Program} {s : Store} {env : Array Value}
  {d i : Nat} {x y z : Code} {t u r a : Spec.Term}

def StrictLink (p : Program) (i : Nat) (f : Value → Value → Value → Value) :=
  i < p.decls.size ∧ Implements p.decls[i]!.op (.ternary 7 f)

def strictLink (p : Program) (i : Nat) (name : Name) (f : Value → Value → Value → Value)
    (linked : builtin? name = some (.ternary 7 f)) :
    Option (PLift (StrictLink p i f)) :=
  if bound : i < p.decls.size then
    match op : p.decls[i]!.op with
    | .prim prim key valid =>
      if h : key = name ∧ key ≠ .anonymous then
        some ⟨by
          obtain ⟨rfl,ne⟩ := h
          cases Option.some.inj (linked.symm.trans (valid ne))
          exact ⟨bound,key,valid,op⟩⟩
      else none
    | _ => none
  else none

theorem Realizes.strictTernary {f : Value → Value → Value → Value}
    (valid : Produced p s.constants s.memo) (link : StrictLink p i f)
    (lhs : ∀ s, Produced p s.constants s.memo → Realizes (Remember p P) s (demand p d env x) t)
    (rhs : ∀ s, Produced p s.constants s.memo → Realizes (Remember p Q) s (demand p d env y) u)
    (third : ∀ s, Produced p s.constants s.memo → Realizes (Remember p R) s (demand p d env z) r)
    (result : ∀ v w j s₁ s₂ s₃, P.holds (v, s₁) t → Q.holds (w, s₂) u → R.holds (j, s₃) r →
      S.holds (unaryResult (fun k => binaryResult (f k) w j) v, s₃) a) :
    Realizes (Remember p S) s (eval p (d+1) env (.call i #[x,y,z])) a := by
  obtain ⟨bound,key,cert,entry⟩ := link
  rw [eval.eq_def]
  apply Realizes.tick
  intro live
  simp only [entry_eq p _ i bound, entry, show (#[x,y,z] : Array Code).isEmpty = false from rfl,
    Bool.false_and, Bool.false_eq_true, ite_false, show (#[x,y,z] : Array Code).size = 3 from rfl,
    BEq.rfl, ite_true, get_bind_eq] at live ⊢

  have next (s0 : Store) (ok : Produced p s0.constants s0.memo) : Realizes (Remember p S) s0 (do
      let v ← demand p d env x
      let w ← demand p d env y
      let j ← demand p d env z
      if let .stuck .. := v then return v
      if let .stuck .. := w then return w
      if let .stuck .. := j then return j
      return f v w j) a := by
    refine Realizes.bind (lhs _ ok) ?_ ?_
    · intro v
      apply NoRefuel.bind (NoRefuel.demand _ _ _ _)
      intro w
      apply NoRefuel.bind (NoRefuel.demand _ _ _ _)
      intro j
      repeat' first | exact NoRefuel.pure _ | split
    intro v s₁ hv
    refine Realizes.bind (rhs _ hv.2) ?_ ?_
    · intro w
      apply NoRefuel.bind (NoRefuel.demand _ _ _ _)
      intro j
      repeat' first | exact NoRefuel.pure _ | split
    intro w s₂ hw
    refine Realizes.bind (third _ hw.2) ?_ ?_
    · intro j
      repeat' first | exact NoRefuel.pure _ | split
    intro j s₃ hj _
    have eq : (do if let .stuck .. := v then return v
                  if let .stuck .. := w then return w
                  if let .stuck .. := j then return j
                  return f v w j : EvalM Value) s₃ =
        (unaryResult (fun k => binaryResult (f k) w j) v, s₃) := by
      cases v <;> first | rfl | exact binaryReturn (f _) w j s₃
    rw [eq]
    exact ⟨result v w j s₁ s₂ s₃ hv.1 hw.1 hj.1, hj.2⟩
  split at live
  · rename_i h
    rw [ite_eq_left h]
    exact next {debit s with calls := s.calls.modify i (· + 1)} valid live
  · rename_i h
    rw [ite_eq_right h]
    exact next (debit s) valid live
end Lean.Kernel.VM.Refinement
