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
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec

/-!
The unary and binary fast paths demand their inputs and propagate stuck
values. Their correctness reduces to a property of the primitive function
on represented operands.
-/

namespace Lean.Kernel.VM.Refinement
open Lean

variable {c : Context} {P Q R : ValueRep c} {p : Program} {s : Store} {env : Array Value}
  {d i : Nat} {x y : Code} {t u r : Spec.Term}

def Implements (op : Op) (f : Prim) := ∃ key h, op = .prim f key h

def unaryResult (f : Value → Value) (x : Value) :=
  if let .stuck _ := x then x else f x

def binaryResult (f : Value → Value → Value) (x y : Value) :=
  if let .stuck _ := x then x else if let .stuck _ := y then y else f x y

theorem unaryReturn (f : Value → Value) (x : Value) (s : Store) :
    (do if let .stuck .. := x then return x
        return f x : EvalM Value) s = (unaryResult f x, s) := by
  cases x <;> rfl

theorem binaryReturn (f : Value → Value → Value) (x y : Value) (s : Store) :
    (do if let .stuck .. := x then return x
        if let .stuck .. := y then return y
        return f x y : EvalM Value) s = (binaryResult f x y, s) := by
  unfold binaryResult
  split
  · rfl
  · split <;> rfl

theorem Realizes.unaryPrim {f : Value → Value}
    (valid : Produced p s.constants s.memo)
    (bound : i < p.decls.size) (entry : Implements p.decls[i]!.op (.unary f))
    (arg : ∀ s, Produced p s.constants s.memo → Realizes (Remember p P) s (demand p d env x) t)
    (result : ∀ v s', P.holds (v, s') t → Q.holds (unaryResult f v, s') r) :
    Realizes (Remember p Q) s (eval p (d+1) env (.call i #[x])) r := by
  obtain ⟨key, cert, entry⟩ := entry
  rw [eval.eq_def]
  apply Realizes.tick
  intro live
  simp only [entry_eq p _ i bound, entry, show (#[x] : Array Code).isEmpty = false from rfl,
    Bool.false_and, Bool.false_eq_true, ite_false, show (#[x] : Array Code).size = 1 from rfl,
    BEq.rfl, ite_true, get_bind_eq] at live ⊢
  have next (u : Store) (ok : Produced p u.constants u.memo) : Realizes (Remember p Q) u (do
      let v ← demand p d env x
      if let .stuck .. := v then return v
      return f v) r := by
    refine Realizes.bind (arg u ok) ?_ ?_
    · intro v
      split <;> exact .pure _
    intro v s' h _
    rw [unaryReturn]
    exact ⟨result v s' h.1, h.2⟩
  split at live
  · rename_i h
    rw [ite_eq_left h]
    exact next {debit s with calls := s.calls.modify i (· + 1)} valid live
  · rename_i h
    rw [ite_eq_right h]
    exact next (debit s) valid live

theorem Realizes.binaryPrim {f : Value → Value → Value}
    (valid : Produced p s.constants s.memo)
    (bound : i < p.decls.size) (entry : Implements p.decls[i]!.op (.binary f))
    (lhs : ∀ s, Produced p s.constants s.memo → Realizes (Remember p P) s (demand p d env x) t)
    (rhs : ∀ s, Produced p s.constants s.memo → Realizes (Remember p Q) s (demand p d env y) u)
    (result : ∀ v w s' s'', P.holds (v, s') t → Q.holds (w, s'') u →
      R.holds (binaryResult f v w, s'') r) :
    Realizes (Remember p R) s (eval p (d+1) env (.call i #[x,y])) r := by
  obtain ⟨key, cert, entry⟩ := entry
  rw [eval.eq_def]
  apply Realizes.tick
  intro live
  simp only [entry_eq p _ i bound, entry, show (#[x,y] : Array Code).isEmpty = false from rfl,
    Bool.false_and, Bool.false_eq_true, ite_false, show (#[x,y] : Array Code).size = 2 from rfl,
    BEq.rfl, ite_true, get_bind_eq, exposePair_demand] at live ⊢
  have next (s0 : Store) (ok : Produced p s0.constants s0.memo) : Realizes (Remember p R) s0 (do
      let v ← demand p d env x
      let w ← demand p d env y
      if let .stuck .. := v then return v
      if let .stuck .. := w then return w
      return f v w) r := by
    refine Realizes.bind (lhs _ ok) ?_ ?_
    · intro v
      apply NoRefuel.bind (NoRefuel.demand _ _ _ _)
      intro w
      repeat' first | exact NoRefuel.pure _ | split
    intro v s' hv
    refine Realizes.bind (rhs _ hv.2) ?_ ?_
    · intro w
      repeat' first | exact NoRefuel.pure _ | split
    intro w s'' hw _
    rw [binaryReturn]
    exact ⟨result v w s' s'' hv.1 hw.1, hw.2⟩
  split at live
  · rename_i h
    rw [ite_eq_left h]
    exact next {debit s with calls := s.calls.modify i (· + 1)} valid live
  · rename_i h
    rw [ite_eq_right h]
    exact next (debit s) valid live

end Lean.Kernel.VM.Refinement
