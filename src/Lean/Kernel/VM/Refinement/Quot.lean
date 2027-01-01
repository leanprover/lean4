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
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Refinement.Constructor
import all Lean.Kernel.VM.Refinement.General
import all Lean.Kernel.VM.Refinement.StrictCall
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Callback
import all Lean.Kernel.VM.Refinement.Partial
import all Lean.Kernel.VM.Refinement.Cases
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec

/-! Quotients retain only the representative in the VM and in the specification. -/

namespace Lean.Kernel.VM.Refinement
open Lean

variable {c : Context} {p : Program} {Γ : List Slot} {i : Nat}
  {α rel a : Expr} {us : List Level} {x : Code} {ty : ScalarType}

theorem Returns.quot {q : QuotVal} {k : Nat} {t u v : Spec.Term}
    (prim : Spec.primitive? c.env c.limit ``Quot.mk k = none)
    (lookup : c.env.find? ``Quot.mk = some (.quotInfo q)) (arity : q.levelParams.length = k)
    (kind : q.kind = .ctor) :
    Returns c (apps (.const ``Quot.mk k) [t,u,v]) [] (.quot v) := by
  refine Returns.app (Returns.app (Returns.app ⟨1,?_⟩))
  simp [Spec.eval,Spec.step,Spec.constant,prim,lookup,show (ConstantInfo.quotInfo q).levelParams.length = k from arity,kind,guard]

theorem invokeQuotWith {P : ValueRep c} {s : Store} {k : Nat} {v : Value} {t u : Spec.Term}
    (bound : i < p.decls.size) (entry : p.decls[i]!.op = .ctor 0 2)
    (name : p.decls[i]!.name = ``Quot.mk) (prev : Produced p s.constants s.memo)
    (ret : Returns c t [] (.quot u)) (closed : Soundness.Closed u)
    (notThunk : ∀ j, v ≠ .thunk j) (item : ∀ w, P.holds (v,w) u) :
    Realizes (Remember p (QuotRep P)) s
      (invoke p k i #[.erased,.erased,v]) t := by
  cases k with
  | zero =>
    rw [invoke.eq_def]
    exact fun h => False.elim (h rfl)
  | succ k =>
    intro h
    rw [invoke_ctor bound entry,bind_eq] at h ⊢
    rw [name]
    have stable : ∀ (u : Store), Produced p u.constants u.memo →
        let out := strictFields p k p.decls[i]!.lazyMask #[.erased,.erased,v] 2 (countCall u i)
        out.2.left ≠ 0 → out.1 = #[v] ∧ Produced p out.2.constants out.2.memo := by
      intro u prior
      refine Realizes.strict (inv := fun vs z => vs = #[v] ∧ Produced p z.constants z.memo)
        ⟨rfl,by rwa [countCall_constants, countCall_memo]⟩ ?_
      rintro vs z j m d ⟨rfl,_⟩ eq
      exact False.elim ((Strict.empty.push notThunk) j m eq)
    obtain ⟨field, after⟩ := stable _ prev h
    exact ⟨.inl ⟨v,congrArg _ field,_,ret,closed,item⟩,after⟩

theorem invokeQuot {s : Store} {k : Nat} {v : Value} {t u : Spec.Term}
    (bound : i < p.decls.size) (entry : p.decls[i]!.op = .ctor 0 2)
    (name : p.decls[i]!.name = ``Quot.mk) (prev : Produced p s.constants s.memo)
    (ret : Returns c t [] (.quot u)) (closed : Soundness.Closed u) (item : (ty.rep c).holds (v,s) u) :
    Realizes (Remember p ((ScalarType.quot ty).rep c)) s
      (invoke p k i #[.erased,.erased,v]) t :=
  invokeQuotWith bound entry name prev ret closed (ScalarType.notThunk item) (ScalarType.restate item)

theorem NatCode.quot {q : QuotVal}
    (bound : i < p.decls.size) (len : p.decls[i]!.arity = 3)
    (entry : p.decls[i]!.op = .ctor 0 2) (name : p.decls[i]!.name = ``Quot.mk)
    (prim : Spec.primitive? c.env c.limit ``Quot.mk us.length = none)
    (lookup : c.env.find? ``Quot.mk = some (.quotInfo q)) (arity : q.levelParams.length = us.length)
    (kind : q.kind = .ctor) (src : NatCode c p Γ x a ty) :
    NatCode c p Γ (.call i #[.erased,.erased,x])
      (.app (.app (.app (.const ``Quot.mk us) α) rel) a) (.quot ty) := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  let post := fun (xs : Array Value) (u : Store) =>
    Produced p u.constants u.memo ∧ ∃ v, xs = #[.erased,.erased,v] ∧ (ty.rep c).holds (v,u) (ρ.read a)
  have values : Arguments p env post (debit s) #[] #[.erased,.erased,x].toList := by
    refine Arguments.erased c valid .empty ?_
    intro u prev hs
    refine Arguments.erased c prev hs ?_
    intro w ok hw
    refine Arguments.scalar (src.ready limit slots) ok hw ?_
    intro v r after _ result
    exact .nil ⟨after,v,rfl,result⟩
  rw [eval.eq_def]
  simp only [PackedCtor.normal, PackedCtor.finish, ← evalArgs.eq_def]
  apply Realizes.tick
  intro live
  simp only [entry_eq p _ i bound,entry,len,beq_iff_eq, Bool.and_eq_true,
    (by decide : ¬ (3:Nat) = 0), and_false, ite_false,bind_eq,show ∀ u, (get : EvalM Store) u = (u,u) from fun _ => rfl] at live ⊢
  rw [finish_ctor bound entry (by rw [len]; decide)] at live ⊢
  have inputs := Realizes.evalArgs (d := d) values ((NoRefuel.call _ _ _ _).start live)
  obtain ⟨prev, v, eq, item⟩ := inputs
  have sz := congrArg Array.size eq
  refine Realizes.callSaturated bound (len.trans sz.symm) (by rw [sz]; exact Nat.succ_ne_zero 2) ?_ live
  intro k
  rw [eq]
  exact invokeQuot bound entry name prev (Returns.quot prim lookup arity kind) (ρ.read_closed a) item

theorem NatCode.quotFn {q : QuotVal} {args : FieldTypes} {out : MethodResult}
    (program : c.program = some p)
    (bound : i < p.decls.size) (len : p.decls[i]!.arity = 3)
    (entry : p.decls[i]!.op = .ctor 0 2) (name : p.decls[i]!.name = ``Quot.mk)
    (prim : Spec.primitive? c.env c.limit ``Quot.mk us.length = none)
    (lookup : c.env.find? ``Quot.mk = some (.quotInfo q)) (arity : q.levelParams.length = us.length)
    (kind : q.kind = .ctor) (src : Parameter c p Γ x a (.method args out)) :
    NatCode c p Γ (.call i #[.erased,.erased,x])
      (.app (.app (.app (.const ``Quot.mk us) α) rel) a) (.quotFn args out) := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  let rep := FunctionRep c (args.reps c) (out.rep c)
  let post := fun (xs : Array Value) (u : Store) =>
    Produced p u.constants u.memo ∧ ∃ v, xs = #[.erased,.erased,v] ∧ ∀ w, rep.holds (v,w) (ρ.read a)
  have values : Arguments p env post (debit s) #[] #[.erased,.erased,x].toList := by
    refine Arguments.erased c valid .empty ?_
    intro u prev hs
    refine Arguments.erased c prev hs ?_
    intro w ok _
    refine Arguments.cons (R := Remember p ((Slot.method args out).rep c p)) (term := ρ.read a) ?_ ?_
    · intro s' k eq
      apply src.sound limit slots
      change Produced p s'.toMemory.constants s'.toMemory.memo
      rwa [eq]
    intro v r hv
    exact .nil ⟨hv.2,v,rfl,FunctionRep.ofMethod (args := args) (out := out) program hv.1⟩
  rw [eval.eq_def]
  simp only [PackedCtor.normal, PackedCtor.finish, ← evalArgs.eq_def]
  apply Realizes.tick
  intro live
  simp only [entry_eq p _ i bound,entry,len,beq_iff_eq, Bool.and_eq_true,
    (by decide : ¬ (3:Nat) = 0), and_false, ite_false,bind_eq,show ∀ u, (get : EvalM Store) u = (u,u) from fun _ => rfl] at live ⊢
  rw [finish_ctor bound entry (by rw [len]; decide)] at live ⊢
  have inputs := Realizes.evalArgs (d := d) values ((NoRefuel.call _ _ _ _).start live)
  obtain ⟨prev, v, eq, item⟩ := inputs
  have sz := congrArg Array.size eq
  refine Realizes.callSaturated bound (len.trans sz.symm) (by rw [sz]; exact Nat.succ_ne_zero 2) ?_ live
  intro k
  rw [eq]
  exact invokeQuotWith bound entry name prev (Returns.quot prim lookup arity kind) (ρ.read_closed a)
    (item s).1 item

theorem Callback.quot {q : QuotVal}
    (bound : i < p.decls.size) (len : p.decls[i]!.arity = 3)
    (entry : p.decls[i]!.op = .ctor 0 2) (name : p.decls[i]!.name = ``Quot.mk)
    (prim : Spec.primitive? c.env c.limit ``Quot.mk us.length = none)
    (lookup : c.env.find? ``Quot.mk = some (.quotInfo q)) (arity : q.levelParams.length = us.length)
    (kind : q.kind = .ctor) :
    Callback c p Γ (.call i #[.erased,.erased]) (.app (.app (.const ``Quot.mk us) α) rel)
      (.cons ty .nil) (.quot ty) := by
  constructor
  intro env ρ limit slots d s valid
  refine Callback.capture bound (by rw [len]; decide) (by rw [entry]; rfl)
    (by simp [Cases.count]) ?_
  refine Arguments.erased c valid .empty ?_
  intro u prev hs
  refine Arguments.erased c prev hs ?_
  intro w ok hw
  refine .nil ⟨rfl,ok,?_⟩
  rintro ⟨ws⟩ ts fields s' good k
  change RecordFields c [_] ws ts at fields
  cases fields with
  | @cons _ x _ _ _ _ closed head rest =>
    cases rest
    refine Realizes.callSaturated (xs := #[.erased,.erased,x]) bound len (by simp) ?_
    intro _
    exact invokeQuot bound entry name good (Returns.quot prim lookup arity kind) closed (head s')

theorem Callback.quotFn {q : QuotVal} {args : FieldTypes} {out : MethodResult}
    (bound : i < p.decls.size) (len : p.decls[i]!.arity = 3)
    (entry : p.decls[i]!.op = .ctor 0 2) (name : p.decls[i]!.name = ``Quot.mk)
    (prim : Spec.primitive? c.env c.limit ``Quot.mk us.length = none)
    (lookup : c.env.find? ``Quot.mk = some (.quotInfo q)) (arity : q.levelParams.length = us.length)
    (kind : q.kind = .ctor) :
    Callback c p Γ (.call i #[.erased,.erased]) (.app (.app (.const ``Quot.mk us) α) rel)
      (.method args out .nil) (.quotFn args out) := by
  constructor
  intro env ρ limit slots d s valid
  refine Callback.capture bound (by rw [len]; decide) (by rw [entry]; rfl)
    (by simp [Cases.count]) ?_
  refine Arguments.erased c valid .empty ?_
  intro u prev hs
  refine Arguments.erased c prev hs ?_
  intro w ok hw
  refine .nil ⟨rfl,ok,?_⟩
  rintro ⟨ws⟩ ts fields s' good k
  change RecordFields c [_] ws ts at fields
  cases fields with
  | @cons _ x _ _ _ _ closed head rest =>
    cases rest
    refine Realizes.callSaturated (xs := #[.erased,.erased,x]) bound len (by simp) ?_
    intro _
    exact invokeQuotWith bound entry name good (Returns.quot prim lookup arity kind) closed (head s').1 head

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

theorem Reduces.quotLift {q : QuotVal} {k : Nat} {t α r β f h x : Spec.Term}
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

end Lean.Kernel.VM.Refinement
