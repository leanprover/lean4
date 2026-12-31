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
import all Lean.Kernel.VM.Refinement.Callback
import all Lean.Kernel.VM.Refinement.Record
import all Lean.Kernel.VM.Refinement.General
import all Lean.Kernel.VM.Refinement.StrictCall
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Refinement.Curry
import all Lean.Kernel.VM.Refinement.Arity
import all Lean.Kernel.VM.Refinement.Partial
import all Lean.Kernel.VM.Refinement.Definition

/-! A partially applied function may return a second function. Split its operands
at the arity of the first call, including calls to a shared constant. -/

namespace Lean.Kernel.VM.Refinement
open Lean

variable {c : Context} {p : Program} {s : Store} {xs ys : Array Value}
  {Γ Δ : List Slot} {e fn : Expr} {i n d : Nat} {inputs : Array Code} {code : Code}
  {args first rest : FieldTypes} {ret : ScalarType} {vs : List Value} {ts us : List Spec.Term}
  {t : Spec.Term} {v : Value}

def joinSignature (first rest : FieldTypes) : {args : FieldTypes // Split args first rest} :=
  match first with
  | .nil => ⟨rest,by exact ⟨by simp [Cases.count],fun _ => rfl⟩⟩
  | .cons ty tail =>
    let ⟨args,ok⟩ := joinSignature tail rest
    ⟨.cons ty args,⟨by simp only [Cases.count,ok.length]; omega,fun c => congrArg (List.cons _) (ok.fields c)⟩⟩
  | .saturated a t tail =>
    let ⟨args,ok⟩ := joinSignature tail rest
    ⟨.saturated a t args,⟨by simp only [Cases.count,ok.length]; omega,fun c => congrArg (List.cons _) (ok.fields c)⟩⟩
  | .method a t tail =>
    let ⟨args,ok⟩ := joinSignature tail rest
    ⟨.method a t args,⟨by simp only [Cases.count,ok.length]; omega,fun c => congrArg (List.cons _) (ok.fields c)⟩⟩

theorem separate {ps qs : List (ValueRep c)}
    (items : RecordFields c (ps ++ qs) vs ts) :
    ∃ a b u w, vs = a ++ b ∧ ts = u ++ w ∧ RecordFields c ps a u ∧ RecordFields c qs b w := by
  induction ps generalizing vs ts with
  | nil => exact ⟨[],_,[],_,rfl,rfl,.nil,items⟩
  | cons P ps ih =>
    cases items with
    | cons cl val tail =>
      obtain ⟨a,b,u,w,rfl,rfl,left,right⟩ := ih tail
      exact ⟨_::a,b,_::u,w,rfl,rfl,.cons cl val left,right⟩

/-- All supplied arguments are evaluated once before any group is applied. -/
def Invokes (args : FieldTypes) (fn result : MethodResult) : Prop :=
  ∀ {c : Context} {p : Program} {s u : Store} {xs : Array Value} {v : Value}
    {t : Spec.Term} {ts : List Spec.Term} {d : Nat},
    (fn.rep c p).holds (v,u) t → RecordFields c (args.reps c) xs.toList ts →
    Produced p s.constants s.memo →
    Realizes (Remember p (result.rep c p)) s (apply p d v xs) (apps t ts)

theorem Invokes.done {out : MethodResult} : Invokes args (.more args out) out :=
  fun fn items ok => fn.1.2 _ _ items _ ok _

theorem Invokes.partial {out : MethodResult} (split : Split args first rest)
    (pos : Cases.count first ≠ 0) (more : Cases.count rest ≠ 0) :
    Invokes first (.more args out) (.more rest out) :=
  fun fn items ok => curryTo (out := out) split pos more fn items ok

theorem combine {mid result : MethodResult}
    (tail : Invokes rest mid result) (pos : xs.size ≠ 0) (more : ys.size ≠ 0)
    (arity : Remaining p xs.size v)
    (head : ∀ k, Realizes (Remember p (mid.rep c p)) s (apply p k v xs) t)
    (fields : RecordFields c (rest.reps c) ys.toList us) (valid : Produced p s.constants s.memo) :
    Realizes (Remember p (result.rep c p)) s (apply p d v (xs ++ ys)) (apps t us) := by
  have ne : (xs ++ ys).size ≠ 0 := by rw [Array.size_append]; omega
  match d with
  | 0 => rw [apply.eq_def]; exact fun live => False.elim (live rfl)
  | 1 =>
    rw [apply.eq_def]
    simp only [Array.isEmpty,decide_eq_true_eq,ne,ite_false,force.eq_def]
    exact fun live => False.elim (live rfl)
  | d+2 =>
    cases arity with
    | stuck why =>
      rw [apply.eq_def]
      simp only [Array.isEmpty,decide_eq_true_eq,ne,ite_false,force.eq_def,pure_bind]
      exact fun _ => ⟨Callback.blocked result c p _ _ _,valid⟩
    | @lambda n body env le =>
      have first := head (d+2)
      if short : xs.size < n then
        rw [apply.eq_def] at first
        simp only [Array.isEmpty,decide_eq_true_eq,pos,ite_false,force_fn,pure_bind,short,ite_true] at first
        rw [← readyFn body env more short]
        intro live
        have h := first ((NoRefuel.apply _ _ _ _).start live)
        exact tail h.1 fields h.2 live
      else
        have eq : n = xs.size := by omega
        subst n
        rw [apply.eq_def] at first
        simp only [Array.isEmpty,decide_eq_true_eq,pos,ite_false,force_fn,pure_bind,Nat.lt_irrefl,
          BEq.rfl,ite_true] at first
        exact Realizes.applyOver more first (fun _ _ h => tail h.1 fields h.2)
    | partialApp i captured bound le =>
      by_cases short : captured.size + xs.size < p.decls[i]!.arity
      · have first := head 3
        rw [apply.eq_def] at first
        simp only [Array.isEmpty,decide_eq_true_eq,pos,ite_false,force_pap,pure_bind] at first
        rw [call.eq_def] at first
        simp only [entry_eq p _ _ bound,Array.size_append,short,ite_true] at first
        intro live
        have h := first ((NoRefuel.apply _ _ _ _).start live)
        have last := tail (d := d+2) h.1 fields h.2
        rw [apply.eq_def] at last live ⊢
        simp only [Array.isEmpty,decide_eq_true_eq,ne,more,ite_false,force_pap,pure_bind,
          Array.append_assoc] at last live ⊢
        exact last live
      have len : p.decls[i]!.arity = captured.size+xs.size := by omega
      rw [apply.eq_def]
      simp only [Array.isEmpty,decide_eq_true_eq,ne,ite_false,force_pap,pure_bind,← Array.append_assoc]
      cases d with
      | zero =>
        rw [call.eq_def]
        simp only [entry_eq p _ i bound,Array.size_append,len,
          show ¬captured.size+xs.size+ys.size < captured.size+xs.size by omega,
          show captured.size+xs.size+ys.size > captured.size+xs.size by omega,ite_true,ite_false]
        intro live
        simp only [call.eq_def,bind_eq,apply.eq_def,exhausted] at live
        exact False.elim (live rfl)
      | succ d =>
        have first := head (d+2)
        rw [apply.eq_def] at first
        simp only [Array.isEmpty,decide_eq_true_eq,pos,ite_false,force_pap,pure_bind] at first
        exact Realizes.callOver bound more (by rw [Array.size_append,len]) first
          (fun _ _ h => tail h.1 fields h.2)

theorem Invokes.more {mid result : MethodResult}
    (split : Split args first rest) (pos : Cases.count first ≠ 0) (more : Cases.count rest ≠ 0)
    (tail : Invokes rest mid result) : Invokes args (.more first mid) result := by
  intro c p s u vals v t ts d fn fields valid
  rw [split.fields] at fields
  obtain ⟨xs,ys,us,ws,eq,rfl,left,right⟩ := separate fields
  have ap : vals = xs.toArray ++ ys.toArray := by apply Array.toList_inj.mp; simp [eq]
  rw [ap,show apps t (us ++ ws) = apps (apps t us) ws by simp [apps]]
  replace left : RecordFields c (first.reps c) xs.toArray.toList us := by simpa
  replace right : RecordFields c (rest.reps c) ys.toArray.toList ws := by simpa
  have a : xs.toArray.size = Cases.count first := by simpa using left.count
  have b : ys.toArray.size = Cases.count rest := by simpa using right.count
  have arity : Remaining p xs.toArray.size v := a.symm ▸ fn.2
  exact combine tail (by omega) (by omega) arity (fn.1.2 _ _ left _ valid) right valid

def MethodResult.slot : MethodResult → Slot
  | .data ty => .value ty
  | .more args out => .method args out

theorem Parameter.invoke {out result : MethodResult} {es : List Expr} {x : Code}
    (src : ∀ ρ : Locals, ρ.read e = apps (ρ.read fn) (es.map ρ.read))
    (cb : Parameter c p Γ x fn (.method first out)) (call : Invokes args (.more first out) result)
    (items : Components c p Γ args inputs.toList es) :
    Parameter c p Γ (.app x inputs) e result.slot := by
  refine ⟨by cases result <;> rfl,?_⟩
  intro env ρ limit slots d s valid
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    rw [eval_app,src ρ]
    apply Realizes.tick
    refine Realizes.bind (cb.sound limit slots d _ valid)
      (fun _ => .bind (.evalArgs _ _ _ _) (fun _ => .apply _ _ _ _)) ?_
    intro v u hv live
    rw [bind_eq] at live ⊢
    have values : Arguments p env (fun vs t => Produced p t.constants t.memo ∧
        RecordFields c (args.reps c) vs.toList (es.map ρ.read)) u #[] inputs.toList := by
      apply items.arguments limit slots hv.2 Strict.empty
      exact fun _ _ prev _ _ fields => ⟨prev,fields⟩
    obtain ⟨prev,fields⟩ := Realizes.evalArgs (d := d) (args := inputs) values
      ((NoRefuel.apply _ _ _ _).start live)
    rw [show result.slot.rep c p = result.rep c p by cases result <;> rfl]
    exact call hv.1 fields prev live

def invokeTypes (fn : MethodResult) (n : Nat) :
    Option {sig : FieldTypes × MethodResult // Invokes sig.1 fn sig.2} := do
  match (dependent := true) fn with
  | .data _ => none
  | .more first out =>
    if n = Cases.count first then return ⟨(first,out),Invokes.done⟩
    if n < Cases.count first then
      let ⟨⟨args,rest⟩,split⟩ ← splitSignature first n
      if pos : Cases.count args ≠ 0 ∧ Cases.count rest ≠ 0 then
        return ⟨(args,.more rest out),Invokes.partial split pos.1 pos.2⟩
      else none
    else
      let ⟨⟨rest,result⟩,tail⟩ ← invokeTypes out (n - Cases.count first)
      if pos : Cases.count first ≠ 0 ∧ Cases.count rest ≠ 0 then
        let ⟨args,split⟩ := joinSignature first rest
        return ⟨(args,result),Invokes.more split pos.1 pos.2 tail⟩
      else none

theorem Parameter.uncurry (source : Parameter c p Γ code e (.curried first rest ret))
    (split : Split args first rest) (pos : Cases.count first ≠ 0) (more : Cases.count rest ≠ 0) :
    Callback c p Γ code e args ret := by
  constructor
  intro env ρ limit bindings k s valid live
  obtain ⟨⟨cb,arity⟩,prev⟩ := source.sound limit bindings k s valid live
  refine ⟨⟨cb.1,?_⟩,prev⟩
  intro vals ts fields u ok fuel
  exact Invokes.more (mid := .more rest (.data ret)) split pos more Invokes.done
    ⟨cb,arity⟩ fields ok

theorem Parameter.curried {n : Name} {k : Nat} {defn : DefinitionVal}
    {es : List Expr} {body : Code} {src : Expr}
    (program : c.program = some p) (source : ∀ ρ : Locals, ρ.read e = apps (.const n k) (es.map ρ.read))
    (decl : SafeDefinition c n k defn) (bound : i < p.decls.size)
    (entry : p.decls[i]!.op = .body body) (short : inputs.size < p.decls[i]!.arity)
    (arity : Cases.count first = p.decls[i]!.arity - inputs.size)
    (bindings : Bindings c p Γ [] defn.value inputs.toList es Δ src)
    (front : Callback.strip (Cases.count first) src = some fn)
    (result : Parameter c p (Cases.frame Δ first true) body fn (.callback rest ret)) :
    Parameter c p Γ (.call i inputs) e (.curried first rest ret) := by
  refine ⟨rfl,?_⟩
  intro env ρ limit slots d s valid live
  have shape := HasArity.pap (xs := inputs) (n := Cases.count first) c bound (by omega)
    (by omega) (by rw [entry]; rfl)
  have h := Callback.definitionTo (out := ExactCallbackRep c p rest ret) program source decl bound
    entry short arity bindings front result.sound limit slots valid live
  exact ⟨⟨h.1,shape env d s live⟩,h.2⟩

theorem Parameter.impossible (dead : ∀ ty, NatCode c p Γ code e ty) :
    Parameter c p Γ code e (.callback args ret) := by
  refine ⟨rfl,?_⟩
  intro env ρ limit slots d s valid live
  have n := (dead .nat).sound limit slots d s valid live
  have b := (dead .erased).sound limit slots d s valid live
  refine ⟨?_,n.2⟩
  rcases n.1 with ⟨_,eq,_⟩ | ⟨why,eq⟩
  · rcases b.1 with eq' | ⟨_,eq'⟩ <;> cases eq.symm.trans eq'
  · change (eval p d env code s).1 = .stuck why at eq
    change (ExactCallbackRep c p args ret).holds ((eval p d env code s).1,(eval p d env code s).2) (ρ.read e)
    rw [eq]
    exact ⟨Callback.stuck,.stuck _⟩

end Lean.Kernel.VM.Refinement
