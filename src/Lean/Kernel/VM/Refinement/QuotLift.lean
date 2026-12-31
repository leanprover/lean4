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
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.StrictCall
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Refinement.Call
import all Lean.Kernel.VM.Refinement.Callback
import all Lean.Kernel.VM.Refinement.Apply
import all Lean.Kernel.VM.Refinement.Curry
import all Lean.Kernel.VM.Refinement.FieldRules
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec

/-! Eliminate a quotient by applying the validated callback to the stored representative. -/

namespace Lean.Kernel.VM.Refinement
open Lean

variable {c : Context} {p : Program} {s : Store} {ty out : ScalarType}
  {q : QuotVal} {k d : Nat} {t α r β f h x : Spec.Term}

theorem Reduces.quotTransport {α x motive minor y pf v : Spec.Term}
    (eq : Spec.hasEqRec c.env) (quot : Spec.hasQuotTransport c.env)
    (proof : pf.isAppOfArity ``Quot.liftIndepPr1 6) (major : Returns c y [] (.quot v)) :
    Reduces c (apps (.const ``Eq.rec 2) [α,x,motive,minor,y,pf]) minor := by
  intro args z ret
  obtain ⟨i,hi⟩ := major.eventually
  obtain ⟨j,hj⟩ := ret.eventually
  apply (Returns.apps_iff _).mpr
  refine ⟨max i j + 1,?_⟩
  have prim : Spec.primitive? c.env c.limit ``Eq.rec 2 = some (Spec.eqRec c.env) := by
    simp [Spec.primitive?,eq]
  simp [Spec.eval,Spec.step,Spec.constant,prim,Spec.eqRec,guard,proof,quot,Spec.isQuot,
    hi _ (Nat.le_max_left _ _),hj _ (Nat.le_max_right _ _)]

theorem Reduces.quotLift
    (prim : Spec.primitive? c.env c.limit ``Quot.lift k = none)
    (lookup : c.env.find? ``Quot.lift = some (.quotInfo q)) (arity : q.levelParams.length = k)
    (kind : q.kind = .lift) (major : Returns c t [] (.quot x)) :
    Reduces c (apps (.const ``Quot.lift k) [α,r,β,f,h,t]) (.app f x) := by
  intro args v ret
  obtain ⟨i,hi⟩ := major.eventually
  obtain ⟨j,hj⟩ := ret.unapp.eventually
  apply (Returns.apps_iff _).mpr
  refine ⟨max i j + 1,?_⟩
  simp [Spec.eval,Spec.step,Spec.constant,prim,lookup,
    show (ConstantInfo.quotInfo q).levelParams.length = k from arity,
    kind,guard,hi _ (Nat.le_max_left _ _),hj _ (Nat.le_max_right _ _)]

theorem Realizes.quotCase {P : ValueRep c} {env : Array Value} {idx : Nat} {body : Code} {e : Spec.Term}
    (fields : FieldRules p)
    (stuck : ∀ s n t, P.holds (.stuck n,s) t)
    (major : ((ScalarType.quot ty).rep c).holds (env[idx]!,s) t)
    (valid : Produced p s.constants s.memo)
    (branch : ∀ (v : Value) (x : Spec.Term), Returns c t [] (.quot x) → Soundness.Closed x →
      (∀ u, (ty.rep c).holds (v,u) x) →
      Realizes (Remember p P) (debit s) (eval p d (extend env #[v]) body) e) :
    Realizes (Remember p P) s
      (eval p (d+1) env (.cases ``Quot (.var idx) #[``Quot.mk] #[body])) e := by
  rw [eval.eq_def]
  simp only [exposeSlot_demand]
  apply Realizes.tick
  cases d with
  | zero =>
    intro live
    rw [demand_step,bind_eq] at live
    simp only [exhausted,fields.stuck] at live
    exact False.elim (live rfl)
  | succ d =>
    simp only [demand_step,pure_bind]
    rcases major with ⟨v,eq,x,ret,cl,item⟩ | ⟨why,eq⟩
    · change env[idx]! = .ctor _ _ _ at eq
      simp only [eq,pure_bind,show 0 < #[``Quot.mk].size from Nat.zero_lt_one,ite_true]
      exact branch v x ret cl item
    · change env[idx]! = .stuck _ at eq
      rw [eq]
      simp only [pure_bind,fields.stuck]
      exact fun _ => ⟨stuck _ _ _,valid⟩

def quotLiftBody : Code := .cases ``Quot (.var 5) #[``Quot.mk] #[.app (.var 3) #[.var 6]]

/-- The callback consumes a representative. The result can itself be a function. -/
structure QuotElim (c : Context) (p : Program) (ty : ScalarType) (Q P : ValueRep c) : Prop where
  stuck : ∀ s n t, P.holds (.stuck n,s) t
  ready : ∀ {v s t}, Q.holds (v,s) t → ∀ i, v ≠ .thunk i
  restate : ∀ {v s t}, Q.holds (v,s) t → ∀ u, Q.holds (v,u) t
  invoke : ∀ {fn u f z x}, Q.holds (fn,u) f → Soundness.Closed x →
    (∀ s, (ty.rep c).holds (z,s) x) → ∀ {s d}, Produced p s.constants s.memo →
    Realizes (Remember p P) s (apply p d fn #[z]) (.app f x)

theorem Realizes.quotLift {fn v : Value} {u : Store} {P Q : ValueRep c}
    (elim : QuotElim c p ty Q P)
    (fields : FieldRules p)
    (prim : Spec.primitive? c.env c.limit ``Quot.lift k = none)
    (lookup : c.env.find? ``Quot.lift = some (.quotInfo q)) (arity : q.levelParams.length = k)
    (kind : q.kind = .lift)
    (cb : Q.holds (fn,u) f)
    (major : ((ScalarType.quot ty).rep c).holds (v,s) t)
    (valid : Produced p s.constants s.memo) :
    Realizes (Remember p P) s
      (eval p d #[.erased,.erased,.erased,fn,.erased,v] quotLiftBody)
      (apps (.const ``Quot.lift k) [α,r,β,f,h,t]) := by
  cases d with
  | zero =>
    rw [eval.eq_def]
    exact fun live => False.elim (live rfl)
  | succ d =>
    refine Realizes.quotCase (ty := ty) (t := t) fields elim.stuck major valid ?_
    intro z x ret cl item
    apply Realizes.expand _ (Reduces.quotLift prim lookup arity kind ret)
    cases d with
    | zero =>
      rw [eval.eq_def]
      exact fun live => False.elim (live rfl)
    | succ d =>
      rw [eval_app]
      apply Realizes.tick
      refine Realizes.bind (R := Remember p Q)
        (t := f) ?_ (fun _ => .bind (.evalArgs _ _ _ _) (fun _ => .apply _ _ _ _)) ?_
      · cases d with
        | zero =>
          rw [eval.eq_def]
          exact fun live => False.elim (live rfl)
        | succ d => exact Realizes.var ⟨elim.restate cb _,valid⟩
      intro g u hg live
      rw [bind_eq] at live ⊢
      cases d with
      | zero =>
        rw [evalArgs.eq_def] at live
        exact False.elim ((NoRefuel.apply _ _ _ _).start live rfl)
      | succ d =>
        rw [evalArgs.eq_def] at live ⊢
        exact elim.invoke hg.1 cl item hg.2 live

theorem Invocation.quotLift {P Q : ValueRep c} {Γ : List Slot} {i : Nat} {xs fn : Code} {a b rel g pf e : Expr}
    {us : List Level} (fields : FieldRules p)
    (len : p.decls[i]!.arity = 6) (elim : QuotElim c p ty Q P)
    (prim : Spec.primitive? c.env c.limit ``Quot.lift us.length = none)
    (lookup : c.env.find? ``Quot.lift = some (.quotInfo q)) (arity : q.levelParams.length = us.length)
    (kind : q.kind = .lift)
    (cb : ∀ {env ρ}, EnoughBytes c → Slots c p Γ env ρ → ∀ d s, Produced p s.constants s.memo →
      Realizes (Remember p Q) s (eval p d env fn) (ρ.read g))
    (base : NatCode c p Γ xs e (.quot ty)) :
    Invocation c p Γ i quotLiftBody [.erased,.erased,.erased,fn,.erased,xs]
      (.app (.app (.app (.app (.app (.app (.const ``Quot.lift us) a) rel) b) g) pf) e) P := by
  intro env ρ limit slots post s valid next
  apply Arguments.erased (s := s) c valid Strict.empty
  intro u prev strict
  apply Arguments.erased c prev strict
  intro u prev strict
  apply Arguments.erased c prev strict
  intro u prev strict
  refine Arguments.cons (R := Remember p Q) (term := ρ.read g) ?_ ?_
  · intro s' d eq
    exact cb limit slots d s' (by
      change Produced p s'.toMemory.constants s'.toMemory.memo
      rw [eq]
      exact prev)
  intro x w hx
  apply Arguments.erased c hx.2 (strict.push (elim.ready hx.1))
  intro u prev strict
  apply Arguments.scalar (base.ready limit slots) prev strict
  intro v t after _ major
  refine Arguments.nil (next _ _ after len.symm ?_)
  intro d state ok
  exact Realizes.quotLift (α := ρ.read a) (β := ρ.read b) (r := ρ.read rel)
    (h := ρ.read pf) elim fields prim lookup arity kind hx.1
    (ScalarType.restate major state) ok

theorem NatCode.quotLift {Γ : List Slot} {i : Nat} {xs fn : Code} {a b rel g pf e : Expr}
    {us : List Level} (fields : FieldRules p)
    (bound : i < p.decls.size) (len : p.decls[i]!.arity = 6)
    (op : p.decls[i]!.op = .body quotLiftBody)
    (prim : Spec.primitive? c.env c.limit ``Quot.lift us.length = none)
    (lookup : c.env.find? ``Quot.lift = some (.quotInfo q)) (arity : q.levelParams.length = us.length)
    (kind : q.kind = .lift)
    (cb : Callback c p Γ fn g (.cons ty .nil) out)
    (base : NatCode c p Γ xs e (.quot ty)) :
    NatCode c p Γ (.call i #[.erased,.erased,.erased,fn,.erased,xs])
      (.app (.app (.app (.app (.app (.app (.const ``Quot.lift us) a) rel) b) g) pf) e) out := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  have elim : QuotElim c p ty (CallbackRep c p (.cons ty .nil) out) (out.rep c) := by
    refine ⟨out.stuck c,fun hv => hv.1,fun hv _ => hv,?_⟩
    intro fn u f z x hv cl item state k ok
    exact hv.2 #[z] [x] (.cons cl item .nil) state ok k
  exact Invocation.evaluate (Invocation.quotLift fields len elim prim lookup arity kind cb.sound base)
    bound op (by omega) limit slots valid

theorem Invocation.curriedQuot {args : FieldTypes} {Γ : List Slot} {i : Nat} {xs fn : Code} {a b rel g pf e : Expr}
    {us : List Level} (fields : FieldRules p)
    (len : p.decls[i]!.arity = 6) (more : Cases.count args ≠ 0)
    (prim : Spec.primitive? c.env c.limit ``Quot.lift us.length = none)
    (lookup : c.env.find? ``Quot.lift = some (.quotInfo q)) (arity : q.levelParams.length = us.length)
    (kind : q.kind = .lift)
    (cb : Parameter c p Γ fn g (.callback (.cons ty args) out))
    (base : NatCode c p Γ xs e (.quot ty)) :
    Invocation c p Γ i quotLiftBody [.erased,.erased,.erased,fn,.erased,xs]
      (.app (.app (.app (.app (.app (.app (.const ``Quot.lift us) a) rel) b) g) pf) e) (CallbackRep c p args out) := by
  refine Invocation.quotLift (Q := ExactCallbackRep c p (.cons ty args) out) fields len
    ⟨fun _ _ _ => Callback.stuck,fun h => h.1.1,fun hv _ => hv,?_⟩ prim lookup arity kind cb.sound base
  intro fn u f z x hv cl item state k ok live
  have split : Split (.cons ty args) (.cons ty .nil) args :=
    ⟨by simp [Cases.count,Nat.add_comm],fun _ => rfl⟩
  have h := curry (d := k) (s := state) (xs := #[z]) (ts := [x]) split (by simp [Cases.count])
    more ⟨hv.1,hv.2⟩ (.cons cl item .nil) ok live
  exact ⟨h.1.1,h.2⟩

end Lean.Kernel.VM.Refinement
