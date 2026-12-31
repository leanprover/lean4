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
import all Lean.Kernel.VM.Refinement.ForallFin
import all Lean.Kernel.VM.Refinement.StrictCall
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Basic
import all Lean.Kernel.VM.Refinement.Callback
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Refinement.Call
import all Lean.Kernel.VM.Refinement.FieldRules
import all Lean.Kernel.VM.Refinement.FinCases

/-! Check the unboxed case split and the callback receiving the predecessor index. -/

namespace Lean.Kernel.VM.Refinement
open Lean
open ForallFin (finTy finArgs)

namespace FinCases

def body := Code.cases ``Nat (.var 4) #[``Nat.zero,``Nat.succ] #[.var 2,.app (.var 3) #[.var 5]]

variable {c : Context} {p : Program} {s : Store} {n a z f i t u : Spec.Term}
  {v fn x : Value} {ty : ScalarType} {d k extra : Nat} {P : ValueRep c}

structure Branch (P : ValueRep c) (extra : Nat) : Prop where
  independent : Independent P
  strict : ∀ {v s t}, P.holds (v,s) t → ∀ i, v ≠ .thunk i
  blocked : ∀ {reason s t}, P.holds (.stuck reason,s) t
  observe : ∀ {x t u}, P.holds x u → After c extra t u → P.holds x t

theorem Branch.scalar (ty : ScalarType) : Branch (ty.rep c) 0 :=
  ⟨ty.independent,ScalarType.notThunk,ty.stuck _ _ _ _,
    fun h obs => ScalarType.observes h (obs [] rfl (by simp))⟩

theorem operands {ps : List (ValueRep c)} {vs : List Value} {us : List Spec.Term}
    (items : RecordFields c ps vs us) :
    us.length = ps.length ∧ ∀ u ∈ us, Soundness.Closed u := by
  induction items with
  | nil => simp
  | cons cl _ _ ih => exact ⟨congrArg Nat.succ ih.1,by simpa using And.intro cl ih.2⟩

theorem Branch.callback (args : FieldTypes) (ret : ScalarType) :
    Branch (ExactCallbackRep c p args ret) (Cases.count args) := by
  refine ⟨fun ⦃_ _ _⦄ h _ => h,fun h => h.1.1,⟨Callback.stuck,.stuck _⟩,?_⟩
  intro x t u h obs
  refine ⟨⟨h.1.1,?_⟩,h.2⟩
  intro vs us fields s valid d live
  have r := h.1.2 vs us fields s valid d live
  have hs := operands fields
  exact ⟨ScalarType.observes r.1 (obs us (hs.1.trans (reps_length _ _)) hs.2),r.2⟩

theorem next (cb : (Takes c p finArgs P).holds (fn,s) f)
    (cl : Soundness.Closed u) (arg : ∀ s, (finTy.rep c).holds (.nat k,s) u)
    (valid : Produced p s.constants s.memo) :
    Realizes (Remember p P) s
      (eval p (d+1) #[.erased,.erased,x,fn,.nat (k+1),.nat k] (.app (.var 3) #[.var 5])) (.app f u) := by
  rw [eval_app]
  apply Realizes.tick
  cases d with
  | zero =>
    intro live
    simp only [bind_eq,eval.eq_def,exhausted,evalArgs.eq_def,apply.eq_def] at live
    exact False.elim (live rfl)
  | succ d =>
    have args : evalArgs p (d+1) #[.erased,.erased,x,fn,.nat (k+1),.nat k] #[.var 5] =
        pure #[Value.nat k] := by
      rw [evalArgs.eq_def]
      rfl
    simp only [args,pure_bind]
    refine Realizes.bind (R := Remember p (Takes c p finArgs P)) (t := f)
      (Realizes.var ⟨cb,valid⟩) (fun _ => NoRefuel.apply _ _ _ _) ?_
    intro y w h
    exact h.1.2 #[.nat k] [u] (.cons cl arg .nil) w h.2 _

theorem dispatch (out : Branch P extra) (fields : FieldRules p) (index : Result c extra t z f v)
    (base : P.holds (x,s) z) (cb : (Takes c p finArgs P).holds (fn,s) f)
    (valid : Produced p s.constants s.memo) :
    Realizes (Remember p P) s (eval p d #[.erased,.erased,x,fn,v] body) t := by
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    rw [eval.eq_def]
    simp only [body, exposeSlot_demand]
    apply Realizes.tick
    intro live
    cases d with
    | zero =>
      simp only [demand_step,bind_eq,exhausted,fields.stuck] at live
      exact False.elim (live rfl)
    | succ d =>
      simp only [demand_step,pure_bind,show #[.erased,.erased,x,fn,v][4]! = v from rfl] at live ⊢
      cases index with
      | zero observe =>
        simp only [pure_bind,fields.zero,List.idxOf?_toArray,
          show [``Nat.zero, ``Nat.succ].idxOf? ``Nat.zero = some 0 by simp [List.idxOf?_cons]] at live ⊢
        exact Realizes.var (P := Remember p P)
          ⟨out.observe (out.independent base _) observe,valid⟩ live
      | @succ k u cl arg observe =>
        simp only [pure_bind,fields.succ,List.idxOf?_toArray,
          show [``Nat.zero, ``Nat.succ].idxOf? ``Nat.succ = some 1 by simp [List.idxOf?_cons]] at live ⊢
        have result := next (x := x) (d := d) (s := debit s) (fn := fn) cb cl arg valid live
        exact ⟨out.observe result.1 observe,result.2⟩
      | stuck reason =>
        simp only [pure_bind,fields.stuck]
        exact ⟨out.blocked,valid⟩

def Matches (c : Context) (p : Program) (Γ : List Slot) (x : Code) (e : Expr) (P : ValueRep c) :=
  ∀ {env ρ}, EnoughBytes c → Slots c p Γ env ρ → ∀ d s, Produced p s.constants s.memo →
    Realizes (Remember p P) s (eval p d env x) (ρ.read e)

theorem run {Γ : List Slot} {i : Nat}
    {x fn j : Code} {e a f z n : Expr} {u : Level} (out : Branch P extra)
    (fields : FieldRules p) (ok : FinCases.Rules c extra) (bound : i < p.decls.size)
    (arity : p.decls[i]!.arity = 5)
    (op : p.decls[i]!.op = .body FinCases.body)
    (base : Matches c p Γ x z P)
    (update : Matches c p Γ fn f (Takes c p finArgs P))
    (index : NatCode c p Γ j e finTy) :
    Matches c p Γ (.call i #[.erased,.erased,x,fn,j])
      (.app (.app (.app (.app (.app (.const ``Fin.cases [u]) n) a) z) f) e) P := by
  intro env ρ limit slots d s valid
  cases d
  · rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  refine Realizes.evalBody bound op (by omega) ?_
  apply Arguments.erased (s := debit s) c valid .empty
  intro t prev strict
  apply Arguments.erased c prev strict
  intro t prev strict
  refine Arguments.cons (R := Remember p P) (term := ρ.read z) ?_ ?_
  · intro s' d eq
    exact base limit slots d s' (by
      change Produced p s'.toMemory.constants s'.toMemory.memo
      rw [eq]
      exact prev)
  intro v t hv
  have strict := strict.push (out.strict hv.1)
  refine Arguments.cons (R := Remember p (Takes c p finArgs P)) (term := ρ.read f) ?_ ?_
  · intro s' d eq
    exact update limit slots d s' (by
      change Produced p s'.toMemory.constants s'.toMemory.memo
      rw [eq]
      exact hv.2)
  intro fn u hf
  apply Arguments.scalar (index.ready limit slots) hf.2 (strict.push hf.1.1)
  intro idx w valid _ ha
  refine Arguments.nil ⟨arity.symm,?_⟩
  intro k
  exact FinCases.dispatch out fields
    (ok.result limit (ρ.read_closed n) (ρ.read_closed a) (ρ.read_closed z) (ρ.read_closed f)
      (ρ.read_closed e) ha) (out.independent hv.1 (countCall w i)) hf.1 (by
        rw [countCall_constants, countCall_memo]; exact valid)

end FinCases

theorem NatCode.finCases {c : Context} {p : Program} {Γ : List Slot} {i : Nat}
    {x fn j : Code} {e a f z n : Expr} {u : Level} {ty : ScalarType}
    (fields : FieldRules p) (ok : FinCases.Rules c) (bound : i < p.decls.size)
    (arity : p.decls[i]!.arity = 5)
    (op : p.decls[i]!.op = .body FinCases.body)
    (base : NatCode c p Γ x z ty)
    (update : Callback c p Γ fn f finArgs ty)
    (index : NatCode c p Γ j e finTy) :
    NatCode c p Γ (.call i #[.erased,.erased,x,fn,j])
      (.app (.app (.app (.app (.app (.const ``Fin.cases [u]) n) a) z) f) e) ty := by
  exact ⟨FinCases.run (.scalar ty) fields ok bound arity op base.sound update.sound index⟩

theorem Parameter.finCases {c : Context} {p : Program} {Γ : List Slot} {i : Nat}
    {x fn j : Code} {e a f z n : Expr} {u : Level} {args : FieldTypes} {ty : ScalarType}
    (fields : FieldRules p) (ok : FinCases.Rules c (Cases.count args)) (bound : i < p.decls.size)
    (arity : p.decls[i]!.arity = 5)
    (op : p.decls[i]!.op = .body FinCases.body)
    (base : Parameter c p Γ x z (.callback args ty))
    (update : Parameter c p Γ fn f (.curried finArgs args ty))
    (index : NatCode c p Γ j e finTy) :
    Parameter c p Γ (.call i #[.erased,.erased,x,fn,j])
      (.app (.app (.app (.app (.app (.const ``Fin.cases [u]) n) a) z) f) e) (.callback args ty) := by
  refine ⟨rfl,FinCases.run (.callback args ty) fields ok bound arity op base.sound ?_ index⟩
  intro env ρ limit slots d s valid live
  have h := update.sound limit slots d s valid live
  exact ⟨h.1.1,h.2⟩

end Lean.Kernel.VM.Refinement
