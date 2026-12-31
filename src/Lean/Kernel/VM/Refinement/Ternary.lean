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

/-! A ternary primitive whose first operand is an erased type parameter. -/

namespace Lean.Kernel.VM.Refinement
open Lean

variable {c : Context} {P Q R : ValueRep c} {p : Program} {s : Store} {env : Array Value}
  {d i : Nat} {x y : Code} {t u r : Spec.Term}

def TernaryLink (p : Program) (i : Nat) (f : Value → Value → Value) :=
  i < p.decls.size ∧ Implements p.decls[i]!.op (.ternary 6 (fun _ => f))

def ternaryLink (p : Program) (i : Nat) (name : Name) (f : Value → Value → Value)
    (linked : builtin? name = some (.ternary 6 (fun _ => f))) :
    Option (PLift (TernaryLink p i f)) :=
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

theorem Realizes.typeBinary {f : Value → Value → Value}
    (valid : Produced p s.constants s.memo) (link : TernaryLink p i f)
    (lhs : ∀ s, Produced p s.constants s.memo → Realizes (Remember p P) s (demand p d env x) t)
    (rhs : ∀ s, Produced p s.constants s.memo → Realizes (Remember p Q) s (demand p d env y) u)
    (result : ∀ v w s' s'', P.holds (v, s') t → Q.holds (w, s'') u →
      R.holds (binaryResult f v w, s'') r) :
    Realizes (Remember p R) s (eval p (d+1) env (.call i #[.erased,x,y])) r := by
  obtain ⟨bound,key,cert,entry⟩ := link
  rw [eval.eq_def]
  apply Realizes.tick
  intro live
  simp only [entry_eq p _ i bound, entry, show (#[.erased,x,y] : Array Code).isEmpty = false from rfl,
    Bool.false_and, Bool.false_eq_true, ite_false, show (#[.erased,x,y] : Array Code).size = 3 from rfl,
    BEq.rfl, ite_true, get_bind_eq] at live ⊢
  cases d with
  | zero =>
    split at live <;> simp only [bind_eq,demand_step,exhausted] at live <;> exact (live rfl).elim
  | succ d =>
    have skip : demand p (d+1) env .erased = pure .erased := by rw [demand_step]; rfl
    simp only [show (#[.erased,x,y] : Array Code)[0]! = .erased from rfl, skip] at live ⊢
    have next (s0 : Store) (ok : Produced p s0.constants s0.memo) : Realizes (Remember p R) s0 (do
        let v ← demand p (d+1) env x
        let w ← demand p (d+1) env y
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
      rw [show (do if let .stuck .. := v then return v
                   if let .stuck .. := w then return w
                   return f v w : EvalM Value) s'' = (binaryResult f v w,s'') from binaryReturn f v w s'']
      exact ⟨result v w s' s'' hv.1 hw.1, hw.2⟩
    split at live
    · rename_i h
      rw [ite_eq_left h]
      exact next {debit s with calls := s.calls.modify i (· + 1)} valid live
    · rename_i h
      rw [ite_eq_right h]
      exact next (debit s) valid live

-- The width is part of the source application. A saturated instruction can
-- use a two-argument primitive instead of passing an erased width.
inductive PairLink (p : Program) (i : Nat) (f : Value → Value → Value) (x y : Code) :
    Array Code → Prop where
  | typed (h : TernaryLink p i f) : PairLink p i f x y #[.erased,x,y]
  | direct (bound : i < p.decls.size) (impl : Implements p.decls[i]!.op (.binary f)) :
      PairLink p i f x y #[x,y]

theorem Realizes.pair {f : Value → Value → Value} {args : Array Code}
    (valid : Produced p s.constants s.memo) (link : PairLink p i f x y args)
    (lhs : ∀ s, Produced p s.constants s.memo → Realizes (Remember p P) s (demand p d env x) t)
    (rhs : ∀ s, Produced p s.constants s.memo → Realizes (Remember p Q) s (demand p d env y) u)
    (result : ∀ v w s' s'', P.holds (v,s') t → Q.holds (w,s'') u →
      R.holds (binaryResult f v w,s'') r) :
    Realizes (Remember p R) s (eval p (d+1) env (.call i args)) r := by
  cases link with
  | typed h => exact typeBinary valid h lhs rhs result
  | direct bound impl => exact binaryPrim valid bound impl lhs rhs result

end Lean.Kernel.VM.Refinement
