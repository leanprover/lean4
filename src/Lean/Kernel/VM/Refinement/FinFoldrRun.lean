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
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Refinement.Callback
import all Lean.Kernel.VM.Refinement.Decision
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.RangeRun
import all Lean.Kernel.VM.Refinement.FinFoldr
import all Lean.Kernel.VM.Symbolic

/-! A right fold counts down and passes the index first. A left fold counts up and passes the accumulator first. -/

namespace Lean.Kernel.VM.Refinement.FinFoldr
open Soundness (Closed)
open ForallFin (finTy index)

abbrev params (ty : ScalarType) := FieldTypes.cons finTy (.cons ty .nil)

variable {c : Context} {go : Derive.Pattern} {p : Program} {s : Store} {n i d : Nat}
  {a t f x u h : Spec.Term} {rev : Bool} {v fn acc : Value} {ty : ScalarType}

abbrev State := Option Value × Value

def iter (rev : Bool) (p : Program) (d n : Nat) (fn : Value) (i : Nat) (st : State) : EvalM (ForInStep State) := do
  if ← tick then return .yield (none,← apply p d fn (if rev then #[.nat (n - 1 - i),st.2] else #[st.2,.nat i]))
  else return .done (some (.stuck `fuel),st.2)

theorem spent (i : Nat) (st : State) : NoRefuel (iter rev p d n fn i st) := by
  intro u dead
  rw [iter,bind_eq,tick_zero u dead]
  exact dead

abbrev fields (idx ty : ScalarType) := FieldTypes.cons idx (.cons ty .nil)

abbrev inputs (rev : Bool) (idx ty : ScalarType) :=
  if rev then fields idx ty else fields ty idx

-- The callback can represent either a Fin index or a natural number.
inductive Steps (c : Context) (idx : ScalarType) (f : Spec.Term) (rev : Bool) :
    Nat → Nat → Spec.Term → Spec.Term → Prop
  | prepare {i k : Nat} {x x' t : Spec.Term} (cx' : Closed x') (start : Observes c x' x)
      (rest : Steps c idx f rev i k x' t) : Steps c idx f rev i k x t
  | zero {i : Nat} {x t : Spec.Term} (base : Observes c t x) : Steps c idx f rev i 0 x t
  | succ {i k : Nat} {x t j x' t' : Spec.Term} (cj : Closed j)
      (index : ∀ s, (idx.rep c).holds (.nat (if rev then k else i),s) j)
      (cx' : Closed x') (update : Observes c x' (if rev then .app (.app f j) x else .app (.app f x) j))
      (step : Observes c t t') (rest : Steps c idx f rev (if rev then 0 else i+1) k x' t') :
      Steps c idx f rev i (k+1) x t

theorem sequence {b : Bool} {k : Nat}
    (ok : Rules c go) (limit : EnoughBytes c)
    (ca : Closed a) (ct : Closed t) (cf : Closed f) (cx : Closed x) (cu : Closed u) (ch : Closed h)
    (first : b → t = u) (small : Scalar.bounded k) (value : Returns c u [] (.nat k)) :
    Steps c finTy f true 0 k x (task go b a t f x u h) := by
  induction k generalizing b x u h with
  | zero => exact .zero (ok.base first ca ct cf cx cu ch value)
  | succ k ih =>
    let j := Spec.Term.lit (.natVal k)
    obtain ⟨q,g,cq,cg,observe⟩ := ok.next first ca ct cf cx cu ch value limit (bounded_of_le small (by omega))
    have indexClosed : Closed (index t j g) := by
      intro z l
      simp only [index,Spec.subst,ct z l,cg z l,j]
    have indexRep : ∀ u, (finTy.rep c).holds (.nat k,u) (index t j g) := by
      intro _
      obtain ⟨info,lookup,arity,_,hp,hf⟩ := ok.fin
      exact .inl ⟨j,[g],Returns.ctor (params := [t]) (fields := [j,g])
        rfl lookup arity hp.symm hf.symm,.mkFin (by intro _ _;rfl) cg,.inl ⟨_,rfl,bounded_of_le small (by omega),1,rfl⟩⟩
    let x' := Spec.Term.app (.app f (index t j g)) x
    have cx' : Closed x' := by
      intro z l
      simp only [x',Spec.subst,cf z l,cx z l,indexClosed z l]
    exact .succ indexClosed indexRep cx' (fun _ h => h) observe
      (ih (b := false) cx' (by intro _ _; rfl) cq (by simp) (bounded_of_le small (by omega)) ⟨1,rfl⟩)

theorem run {offset : Nat} {idx : ScalarType} {k : Nat} {finish : State → EvalM Value}
    (nil : ∀ a, finish (none,a) = pure a) (done : ∀ st, NoRefuel (finish st))
    (steps : Steps c idx f rev offset k x t) (start : offset = if rev then 0 else i) (count : i + k = n)
    (cx : Closed x)
    (arg : (CallbackRep c p (inputs rev idx ty) ty).holds (fn,s) f)
    (init : (ty.rep c).holds (acc,s) x) (valid : Produced p s.constants s.memo) :
    Realizes (Remember p (ty.rep c)) s
      (forIn (List.range' i k) (none,acc) (iter rev p d n fn) >>= finish) t := by
  induction steps generalizing i s acc with
  | prepare cx' read _ ih =>
    exact ih start count cx' arg (ScalarType.observes init read) valid
  | zero base =>
    simp only [List.range'_zero,List.forIn_nil,pure_bind,nil]
    exact fun _ => ⟨ScalarType.observes init base,valid⟩
  | @succ off k x t j x' t' cj indexRep cxNext update observe _ ih =>
    let args := if rev then #[Value.nat k,acc] else #[acc,Value.nat i]
    have invoke : Realizes (Remember p (ty.rep c)) (debit s) (apply p d fn args)
        (if rev then .app (.app f j) x else .app (.app f x) j) := by
      subst off
      cases rev
      · exact arg.2 #[acc,.nat i] [x,j] (.cons cx (fun s => ScalarType.restate init s)
          (.cons cj indexRep .nil)) (debit s) valid d
      · exact arg.2 #[.nat k,acc] [j,x] (.cons cj indexRep
          (.cons cx (fun s => ScalarType.restate init s) .nil)) (debit s) valid d
    intro live
    have dead := (NoRefuel.bind (NoRefuel.forInList spent) done).start live
    rw [List.range'_succ,List.forIn_cons] at live ⊢
    simp only [bind_eq,iter,tick_pos s dead,ite_true,show n - 1 - i = k by omega] at live ⊢
    let out := apply p d fn args (debit s)
    have rest : (forIn (List.range' (i+1) k) (none,out.1) (iter rev p d n fn) >>= finish : EvalM Value)
        out.2 |>.2.left ≠ 0 := live
    have active := (NoRefuel.bind (NoRefuel.forInList spent) done).start rest
    have post := invoke active
    have final := ih (i := i+1) (s := out.2) (by rw [start]; cases rev <;> rfl) (by omega) cxNext arg
      (ScalarType.observes post.1 update) post.2 rest
    exact ⟨ScalarType.observes final.1 observe,final.2⟩

theorem evalSteps {idx : ScalarType} {target : Spec.Term}
    (steps : ∀ n, Scalar.bounded n → Returns c t [] (.nat n) → Steps c idx f rev 0 n x target)
    (cx : Closed x) (bound : (NatRep c).holds (v,s) t)
    (arg : (CallbackRep c p (inputs rev idx ty) ty).holds (fn,s) f)
    (init : (ty.rep c).holds (acc,s) x) (valid : Produced p s.constants s.memo) :
    Realizes (Remember p (ty.rep c)) s
      (eval p d #[.erased,v,fn,acc] (.fold rev (.var 1) (.var 2) (.var 3))) target := by
  rw [eval.eq_def]
  cases d with
  | zero => exact fun live => False.elim (live rfl)
  | succ d =>
    apply Realizes.tick
    cases d with
    | zero =>
      intro live
      simp only [bind_eq, demand_step, exhausted] at live
      exact False.elim (live rfl)
    | succ d =>
      have read : demand p (d+1) #[.erased,v,fn,acc] (.var 1) = pure v :=
        ForallFin.fetch p d #[.erased,v,fn,acc] 1 (ScalarType.notThunk (ty := .nat) bound)
      have readFn : demand p (d+1) #[.erased,v,fn,acc] (.var 2) = pure fn :=
        ForallFin.fetch p d #[.erased,v,fn,acc] 2 arg.1
      rcases bound with ⟨n,e,small,value⟩ | ⟨e,he⟩
      · change v = .nat n at e
        subst v
        simp only [read,readFn,pure_bind]
        apply Realizes.bind (R := Remember p (ty.rep c)) (t := x)
        · exact Realizes.var ⟨ScalarType.restate init _,valid⟩
        · intro y
          refine NoRefuel.bind (NoRefuel.forInRange ?_) ?_
          · exact spent
          · intro st
            split <;> exact NoRefuel.pure _
        intro y w h
        rw [Std.Legacy.Range.forIn_eq_forIn_range',show [:n].size = n by simp [Std.Legacy.Range.size]]
        refine run (i := 0) (d := d+1) (k := n) (fn := fn) ?_ ?_ (steps n small value)
          (by cases rev <;> rfl) (Nat.zero_add _) cx arg h.1 h.2
        · intro _; rfl
        · intro st
          split <;> exact NoRefuel.pure _
      · change v = .stuck e at he
        subst v
        simp only [read,pure_bind]
        exact fun _ => ⟨ty.stuck _ _ _ _,valid⟩

end Lean.Kernel.VM.Refinement.FinFoldr
