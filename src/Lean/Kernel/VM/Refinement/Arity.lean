/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Ignored
import all Lean.Kernel.VM.Refinement.Callback
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec

/-! Check the exact remaining arity of a lifted lambda or partial application. -/

namespace Lean.Kernel.VM.Refinement
open Lean

variable {c : Context} {p : Program} {s : Store} {env vs : Array Value}
  {Γ : List Slot} {e : Expr} {i n : Nat} {xs : Array Code} {x : Code}
  {args : FieldTypes} {ret : ScalarType}

def HasArity (p : Program) (x : Code) (n : Nat) :=
  ∀ env d s, (eval p d env x s).2.left ≠ 0 → Remaining p n (eval p d env x s).1

theorem length (c : Context) {as : List Code} :
    Arguments p env (fun values _ => values.size = vs.size + as.length) s vs as := by
  induction as generalizing s vs with
  | nil => exact .nil rfl
  | cons a as ih =>
    let any : ValueRep c := ⟨fun _ _ => True,fun _ _ _ _ _ => True.intro⟩
    refine Arguments.cons (R := any) (term := .stuck) (fun _ _ _ _ => True.intro) ?_
    intro v u _
    have h := ih (vs := vs.push v) (s := u)
    simp only [Array.size_push,Nat.add_right_comm vs.size 1] at h
    exact h

theorem HasArity.lambda (p : Program) (x : Code) (n : Nat) : HasArity p (.lam n x) n := by
  intro env d s live
  cases d with
  | zero => rw [eval.eq_def] at live; exact False.elim (live rfl)
  | succ d =>
    have pos := (NoRefuel.eval _ _ _ _).start live
    rw [eval.eq_def]
    simp only [bind_eq,tick_pos s pos,ite_true]
    exact .fn _ _

theorem HasArity.pap (c : Context) (bound : i < p.decls.size)
    (len : p.decls[i]!.arity = xs.size + n)
    (more : n ≠ 0) (slow : Ignored.ordinary xs.size p.decls[i]!.op) :
    HasArity p (.call i xs) n := by
  intro env d s live
  cases d with
  | zero => rw [eval.eq_def] at live; exact False.elim (live rfl)
  | succ d =>
    have pos := (NoRefuel.eval _ _ _ _).start live
    rw [Ignored.fallback bound (by omega) slow (.inl (by omega))] at live ⊢
    simp only [bind_eq,tick_pos s pos,ite_true] at live ⊢
    have result := Realizes.evalArgs (args := xs) (d := d) (length c)
      ((NoRefuel.call _ _ _ _).start live)
    rw [Array.size_empty,Nat.zero_add,Array.length_toList] at result
    cases d with
    | zero => rw [call.eq_def] at live; exact False.elim (live rfl)
    | succ d =>
      rw [call.eq_def]
      simp only [entry_eq p _ _ bound,get_bind_eq,result,show xs.size < p.decls[i]!.arity by omega,ite_true]
      exact .pap _ _ bound (by rw [result,len])

def checkArity (c : Context) (p : Program) (x : Code) (n : Nat) : Option (PLift (HasArity p x n)) :=
  match x with
  | .lam k _ => if eq : k = n then some ⟨eq ▸ HasArity.lambda _ _ _⟩ else none
  | .call i xs =>
    if ok : i < p.decls.size ∧ p.decls[i]!.arity = xs.size+n ∧ n ≠ 0 ∧
        Ignored.ordinary xs.size p.decls[i]!.op then
      some ⟨HasArity.pap c ok.1 ok.2.1 ok.2.2.1 ok.2.2.2⟩
    else none
  | _ => none

theorem Callback.parameter (cb : Callback c p Γ x e args ret)
    (arity : HasArity p x (Cases.count args)) : Parameter c p Γ x e (.callback args ret) := by
  refine ⟨rfl,?_⟩
  intro env ρ limit slots d s valid live
  obtain ⟨fn,after⟩ := cb.sound limit slots d s valid live
  exact ⟨⟨fn,arity env d s live⟩,after⟩

theorem Parameter.callback (param : Parameter c p Γ x e (.callback args ret)) :
    Callback c p Γ x e args ret := by
  constructor
  intro env ρ limit slots d s valid live
  obtain ⟨h,after⟩ := param.sound limit slots d s valid live
  exact ⟨h.1,after⟩

end Lean.Kernel.VM.Refinement
