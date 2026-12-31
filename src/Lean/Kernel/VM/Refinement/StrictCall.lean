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
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Refinement.Constructor
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.General
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec

/-!
Generic saturated calls for materialized values. A primitive may reject its
operands. The runner reports the first stuck argument in this case.
-/

namespace Lean.Kernel.VM.Refinement
open Lean

variable {c : Context} {p : Program} {s : Store} {n : Name} {i d arity : Nat}
  {t : Spec.Term} {ty : ScalarType} {args : Array Code} {xs env : Array Value} {x : Code}

def finish (read : Bool) (r : Value) (xs : Array Value) : EvalM Value := do
  if r matches .stuck .. then
    for v in xs do
      if let .stuck .. := v then return v
  else if read then
    modify fun s => { s with reads := s.reads + 1 }
  return r

theorem finish_eq (read : Bool) (r : Value) (xs : Array Value) (s : Store) :
    finish read r xs s = (r,countRead read s) ∨ ∃ e, finish read r xs s = (.stuck e, s) := by
  cases r <;> try (left; cases read <;> rfl)
  right
  unfold finish
  simp only [ite_true, ← Array.forIn_toList]
  generalize xs.toList = vs
  induction vs with
  | nil => exact ⟨_, rfl⟩
  | cons v vs ih =>
    rw [List.forIn_cons]
    cases v <;> first | exact ih | exact ⟨_, rfl⟩

theorem finish_live (read : Bool) (r : Value) (xs : Array Value) (s : Store) :
    (finish read r xs s).2.left = s.left := by
  rcases finish_eq read r xs s with h | ⟨e,h⟩ <;> rw [h] <;> cases read <;> rfl

theorem invoke_eq {op : Prim}
    (bound : i < p.decls.size)
    (link : Implements p.decls[i]!.op op) :
    invoke p (d+1) i xs s = (do
      let ys ← strictFields p d p.decls[i]!.lazyMask xs 0
      finish p.decls[i]!.isRead (op.run ys) ys : EvalM Value) (countCall s i) := by
  obtain ⟨key, cert, entry⟩ := link
  rw [invoke.eq_def]
  simp only [entry_eq p _ i bound, entry, get_bind_eq, countCall]
  split <;> rfl

theorem Realizes.invokeMaskedOp {op : Prim} {P : ValueRep c}
    (bound : i < p.decls.size) (entry : Implements p.decls[i]!.op op)
    (strict : StrictAt p.decls[i]!.lazyMask xs)
    (result : ∀ u, u.heap = s.heap → Produced p u.constants u.memo → P.holds (op.run xs,u) t)
    (stuck : ∀ why u, Produced p u.constants u.memo → P.holds (.stuck why,u) t)
    (valid : Produced p s.constants s.memo) :
    Realizes P s (invoke p d i xs) t := by
  intro live
  cases d with
  | zero =>
    rw [invoke.eq_def] at live
    exact False.elim (live rfl)
  | succ d =>
    rw [invoke_eq bound entry, bind_eq] at live ⊢
    rw [finish_live] at live
    cases d with
    | zero =>
      rw [strictFields.eq_def] at live
      exact False.elim (live rfl)
    | succ d =>
      rw [strict.fields]
      have prev : Produced p (countCall s i).constants (countCall s i).memo := by rwa [countCall_constants, countCall_memo]
      rcases finish_eq p.decls[i]!.isRead (op.run xs) xs (countCall s i) with h | ⟨reason,h⟩ <;> rw [h]
      · refine result _ ?_ ?_
        · unfold countRead countCall
          split <;> split <;> rfl
        · cases p.decls[i]!.isRead <;> exact prev
      · exact stuck reason _ prev

theorem Realizes.invokePrim {op : Prim} (bound : i < p.decls.size)
    (entry : Implements p.decls[i]!.op op) (strict : Strict xs)
    (result : (ty.rep c).holds (op.run xs, s) t)
    (valid : Produced p s.constants s.memo) :
    Realizes (Remember p (ty.rep c)) s (invoke p d i xs) t := by
  exact Realizes.invokeMaskedOp bound entry strict.atMask
    (fun u _ prev => ⟨ScalarType.restate result u,prev⟩)
    (fun _ _ prev => ⟨ty.stuck _ _ _ _,prev⟩) valid

theorem Realizes.invokeMasked {mask : Nat} {f : Array Value → Value} {P : ValueRep c}
    (bound : i < p.decls.size) (entry : Implements p.decls[i]!.op (.general arity mask f))
    (strict : StrictAt p.decls[i]!.lazyMask xs)
    (result : ∀ u, u.heap = s.heap → Produced p u.constants u.memo → P.holds (f xs,u) t)
    (stuck : ∀ why u, Produced p u.constants u.memo → P.holds (.stuck why,u) t)
    (valid : Produced p s.constants s.memo) :
    Realizes P s (invoke p d i xs) t :=
  Realizes.invokeMaskedOp bound entry strict result stuck valid

theorem Realizes.invokeGeneral {mask : Nat} {f : Array Value → Value} (bound : i < p.decls.size)
    (entry : Implements p.decls[i]!.op (.general arity mask f)) (strict : Strict xs)
    (result : (ty.rep c).holds (f xs, s) t)
    (valid : Produced p s.constants s.memo) :
    Realizes (Remember p (ty.rep c)) s (invoke p d i xs) t :=
  Realizes.invokePrim bound entry strict result valid

theorem Realizes.invokeStrict (link : GeneralLink p i n arity) (strict : Strict xs)
    (result : ∀ f, builtin? n = some f → (ty.rep c).holds (f.run xs, s) t)
    (valid : Produced p s.constants s.memo) :
    Realizes (Remember p (ty.rep c)) s (invoke p d i xs) t := by
  obtain ⟨cert, entry⟩ := link.entry
  exact Realizes.invokeGeneral link.bound ⟨n, cert, entry⟩ strict (result _ (cert link.name)) valid

def Ready (c : Context) (p : Program) (env : Array Value) (x : Code) (ty : ScalarType)
    (t : Spec.Term) :=
  ∀ d s, Produced p s.constants s.memo → Realizes (Remember p (ty.rep c)) s (eval p d env x) t

def InputsOk (c : Context) (p : Program) (n : Name) (arity : Nat)
    (ty : ScalarType) (t : Spec.Term) (vs : Array Value) (s : Store) :=
  vs.size = arity ∧ Strict vs ∧ Produced p s.constants s.memo ∧
    ∀ f, builtin? n = some f → (ty.rep c).holds (f.run vs, s) t

theorem Realizes.saturatedGeneral {post : Array Value → Store → Prop} {P : ValueRep c}
    {mask : Nat} {f : Array Value → Value}
    (bound : i < p.decls.size) (sizeEq : p.decls[i]!.arity = arity) (ne : arity ≠ 0)
    (link : Implements p.decls[i]!.op (.general arity mask f))
    (values : Arguments p env post (debit s) #[] args.toList)
    (len : ∀ xs u, post xs u → xs.size = arity)
    (body : ∀ xs u, post xs u → ∀ k, Realizes P u (invoke p k i xs) t) :
    Realizes P s (eval p (d+1) env (.call i args)) t := by
  obtain ⟨_, cert, entry⟩ := link
  rw [eval.eq_def]
  simp only [PackedCtor.normal, PackedCtor.finish, ← evalArgs.eq_def]
  apply Realizes.tick
  intro live
  simp only [entry_eq p _ i bound, entry, beq_iff_eq, sizeEq, ne,
    Bool.and_eq_true, and_false, ite_false, ite_self, bind_eq,
    show ∀ u, (get : EvalM Store) u = (u,u) from fun _ => rfl] at live ⊢
  have inputs := Realizes.evalArgs (d := d) values ((NoRefuel.call _ _ _ _).start live)
  have size := len _ _ inputs
  exact Realizes.callSaturated bound (sizeEq.trans size.symm) (size ▸ ne)
    (body _ _ inputs) live

theorem Realizes.generalCall {post : Array Value → Store → Prop} {P : ValueRep c}
    (link : GeneralLink p i n arity)
    (values : Arguments p env post (debit s) #[] args.toList)
    (len : ∀ xs u, post xs u → xs.size = arity)
    (body : ∀ xs u, post xs u → ∀ k, Realizes P u (invoke p k i xs) t) :
    Realizes P s (eval p (d+1) env (.call i args)) t := by
  obtain ⟨cert, entry⟩ := link.entry
  exact Realizes.saturatedGeneral link.bound link.size link.ne ⟨_,cert,entry⟩ values len body

theorem Realizes.strictCall (link : GeneralLink p i n arity)
    (values : Arguments p env (InputsOk c p n arity ty t) (debit s) #[] args.toList) :
    Realizes (Remember p (ty.rep c)) s (eval p (d+1) env (.call i args)) t := by
  apply Realizes.generalCall link values (fun _ _ h => h.1)
  rintro _ _ ⟨_, strict, valid, result⟩ _
  exact Realizes.invokeStrict link strict result valid

theorem Strict.empty : Strict #[] := by
  intro i j
  simp
  intro h
  contradiction

theorem Strict.push {v : Value} (h : Strict xs) (hv : ∀ i, v ≠ .thunk i) : Strict (xs.push v) := by
  intro i j
  by_cases eq : i = xs.size
  · subst i
    simpa [getElem!_def] using hv j
  · simpa [getElem!_def, Array.getElem?_push, eq] using h i j

variable {post : Array Value → Store → Prop} {tail : List Code}

theorem Arguments.scalar (h : Ready c p env x ty t) (prev : Produced p s.constants s.memo) (strict : Strict xs)
    (next : ∀ v u, Produced p u.constants u.memo → Strict (xs.push v) →
       (ty.rep c).holds (v,u) t → Arguments p env post u (xs.push v) tail) :
    Arguments p env post s xs (x :: tail) := by
  refine Arguments.cons (R := Remember p (ty.rep c)) (term := t) ?_ ?_
  · intro s' d eq
    apply h
    change Produced p s'.toMemory.constants s'.toMemory.memo
    rwa [eq]
  · intro v u hv
    exact next v u hv.2 (strict.push (ScalarType.notThunk hv.1)) hv.1

def Erased (c : Context) : ValueRep c where
  holds x _ := x.1 = .erased
  expand _ _ _ _ h := h

theorem Arguments.erased (c : Context) (prev : Produced p s.constants s.memo) (strict : Strict xs)
    (next : ∀ u, Produced p u.constants u.memo → Strict (xs.push .erased) →
      Arguments p env post u (xs.push .erased) tail) :
    Arguments p env post s xs (.erased :: tail) := by
  refine Arguments.cons (R := Remember p (Erased c)) (term := .stuck) ?_ ?_
  · intro s' d eq
    have valid : Produced p s'.constants s'.memo := by change Produced p s'.toMemory.constants s'.toMemory.memo; rwa [eq]
    cases d with
    | zero =>
      rw [eval.eq_def]
      exact fun live => False.elim (live rfl)
    | succ d =>
      rw [eval.eq_def]
      apply Realizes.tick
      exact fun _ => ⟨rfl, valid⟩
  · intro v u hv
    have eq : v = .erased := hv.1
    subst v
    exact next _ hv.2 (strict.push (by intro i h; contradiction))

end Lean.Kernel.VM.Refinement
