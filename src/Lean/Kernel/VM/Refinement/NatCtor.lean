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
import all Lean.Kernel.VM.Refinement.Constructor
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec

/-! The two primitive natural constructors. Zero is cached. Successor demands its argument. -/

namespace Lean.Kernel.VM.Refinement

variable {c : Context} {p : Program} {s : Store} {d i : Nat} {env : Array Value}
  {x : Code} {t : Spec.Term}

def zeroOp := Prim.general 0 0 (fun _ => .nat 0)

def succOp := Scalar.unary fun a => Scalar.num (a + 1)

theorem Realizes.zero (valid : Produced p s.constants s.memo) (decl : ZeroArity p i)
    (entry : Implements p.decls[i]!.op zeroOp) :
    Realizes (Remember p (NatRep c)) s (eval p d env (.call i #[])) (.const ``Nat.zero 0) := by
  obtain ⟨key, cert, entry⟩ := entry
  refine Realizes.constant valid decl ?_ (fun _ _ _ h _ => h)
  intro k s' ok
  cases k with
  | zero =>
    rw [invoke.eq_def]
    exact fun live => False.elim (live rfl)
  | succ k =>
    intro live
    rw [invoke.eq_def] at live ⊢
    simp only [get_bind_eq, entry_eq p _ i decl.1, entry, zeroOp, Prim.run] at live ⊢
    cases k with
    | zero =>
      cases h : p.decls[i]!.isRead <;>
        simp only [strictFields.eq_def, h, Bool.false_eq_true, ite_false, ite_true] at live <;>
        split at live <;> exact False.elim (live rfl)
    | succ k =>
      cases h : p.decls[i]!.isRead <;>
        simp only [strictFields_empty, pure_bind, Bool.false_eq_true, ite_false, ite_true] <;>
        split <;> exact ⟨.inl ⟨0, rfl, rfl, 1, rfl⟩, ok⟩

theorem Returns.succ {a : Nat} (h : Returns c t [] (.nat a)) (limit : EnoughBytes c)
    (bound : Scalar.bounded (a+1)) :
    Returns c (.app (.const ``Nat.succ 0) t) [] (.nat (a+1)) := by
  obtain ⟨k, hk⟩ := h
  apply Returns.app
  refine ⟨k+1, ?_⟩
  simp [Spec.eval, Spec.step, Spec.constant, Spec.primitive?, hk, numeral_ok limit bound]

theorem Realizes.succ (limit : EnoughBytes c) (valid : Produced p s.constants s.memo)
    (bound : i < p.decls.size) (entry : Implements p.decls[i]!.op succOp)
    (arg : ∀ s, Produced p s.constants s.memo → Realizes (Remember p (NatRep c)) s (demand p d env x) t) :
    Realizes (Remember p (NatRep c)) s (eval p (d+1) env (.call i #[x]))
      (.app (.const ``Nat.succ 0) t) := by
  unfold succOp Scalar.unary at entry
  refine Realizes.unaryPrim valid bound entry arg ?_
  intro v s' h
  rcases h with ⟨a, ev, _, ha⟩ | ⟨e, ev⟩
  · change v = .nat a at ev
    subst v
    by_cases bound : Scalar.bounded (a+1)
    · exact .inl ⟨a+1, ite_eq_left bound, bound, ha.succ limit bound⟩
    · exact .inr ⟨`scalarLimit, ite_eq_right bound⟩
  · change v = .stuck e at ev
    subst v
    exact .inr ⟨e, rfl⟩

def boolName (b : Bool) : Name := if b then ``Bool.true else ``Bool.false

structure BoolLayout (env : Decls) (b : Bool) (info : ConstructorVal) : Prop where
  lookup : env.find? (boolName b) = some (.ctorInfo info)
  arity : info.levelParams.length = 0
  tag : info.cidx = b.toNat
  params : info.numParams = 0
  fields : info.numFields = 0

theorem Realizes.boolean {b : Bool} {info : ConstructorVal} {kenv : Decls}
    (ctx : c.env = kenv) (layout : BoolLayout kenv b info)
    (valid : Produced p s.constants s.memo) (decl : ZeroArity p i)
    (op : p.decls[i]!.op = .ctor b.toNat 0) (name : p.decls[i]!.name = boolName b) :
    Realizes (Remember p (BoolRep c)) s (eval p d env (.call i #[])) (.const (boolName b) 0) := by
  have link : CtorLink c p i (boolName b) 0 b.toNat 0 [] [] := by
    refine ⟨decl.1, op, name, decl.2, rfl, ?_, info, ?_, layout.arity, layout.params, layout.fields⟩
    · cases b <;> rfl
    · rw [ctx]
      exact layout.lookup
  intro live
  obtain ⟨⟨fs, result, vs, value, rfl, rfl⟩, after⟩ := Realizes.nullaryCtor link valid live
  exact ⟨.inl ⟨b, by cases b <;> exact value, result⟩, after⟩

end Lean.Kernel.VM.Refinement
