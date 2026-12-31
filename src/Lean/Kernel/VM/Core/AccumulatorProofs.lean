/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Function
import all Lean.Kernel.VM.Refinement.Uncurry
import all Lean.Kernel.VM.Core.Dispatch
import all Lean.Kernel.VM.Core.Eliminator
import all Lean.Kernel.VM.Core.Layout
import all Lean.Kernel.VM.Core.LoopProofs
import all Lean.Kernel.VM.Core.HistoryMethod
import all Lean.Kernel.VM.Core.HistoryProofs
import all Lean.Kernel.VM.Core.Below
import all Lean.Kernel.VM.Core.Jump
import all Lean.Kernel.VM.Refinement.MemoRun
import all Lean.Kernel.VM.Core.TreeJump
import all Lean.Kernel.VM.Core.HistoryChainSource
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.ChunkRead
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.ListItem
import all Lean.Kernel.VM.Refinement.BRec
import all Lean.Kernel.VM.Refinement.BRecHead
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.ArrayOpsProofs

import all Lean.Kernel.VM.Core.AccumulatorSource
import all Lean.Kernel.VM.Core.AccumulatorRun
import all Lean.Kernel.VM.Refinement.BRecAccumulatorRules
import all Lean.Kernel.VM.Refinement.BRecListAccRules

/-!
Applying the history projection is valid for any accumulator.
The induction follows the predecessor supplied by the constructor.
-/

namespace Lean.Kernel.VM.Core.Accumulator
open Lean Refinement Derive
open History (Kind previous ignoreMajor observe)
open Soundness (Closed)

variable {env : Decls} {p : Program} {Γ : List Slot} {xs : Array Value}
  {ρ : Locals} {k : Kind} {go : Pattern} {m f a b step : Expr} {acc : FieldTypes} {out : ScalarType}
  {id d again : Nat} {s : Store} {x y : Code} {t u : Spec.Term}

theorem lambda {code : Code} (nz : Cases.count acc ≠ 0)
    (ready : Ready (contextAt env p) p acc out xs code t)
    (valid : Produced p s.constants s.memo) :
    Realizes (Remember p ((slot acc out).rep (contextAt env p) p)) s
      (eval p d xs (.lam (Cases.count acc) code)) t := by
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d => rw [eval.eq_def]; apply Realizes.tick; exact fun _ => ⟨closure nz ready,valid⟩

def delayed (acc : FieldTypes) (out : ScalarType) : Slot := .below (.more acc (.data out)) 0

def loop (k : Kind) (Γ : List Slot) (again n : Nat) (x y : Code) :=
  Code.cases k.ind (.var Γ.length) k.names
    #[x,Code.letE (History.Below.child Γ (n+k.index) again) y]

-- Cache the result after the recursive hypothesis has received all
-- accumulators. Caching the closure alone would still repeat its body.
inductive Saturated (p : Program) (Γ : List Slot) (n : Nat) (body : Code) : Code → Prop
  | direct : Saturated p Γ n body body
  | memo {id : Nat} (entry : Link p id Γ n (.memo id body)) : Saturated p Γ n body (.jump id #[])

theorem packMethod {v : Value} (nz : Cases.count acc ≠ 0)
    (len : xs.size = Γ.length) (sat : Saturated p Γ (Cases.count acc) x y)
    (ready : Ready (contextAt env p) p acc out (xs.push v) x t) :
    Tree.Ready env p xs v (.more acc (.data out)) (.lam (Cases.count acc) y) t := by
  intro d s valid
  refine lambda nz ?_ valid
  cases sat with
  | direct => exact ready
  | memo entry =>
    intro ws us fields u produced i
    cases i with
    | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
    | succ i =>
      have count := (sizes fields).1.trans (reps_length ..)
      have same : (moveSlots (xs.push v ++ ws.toArray) #[]).shrink (Γ.length + 1 + Cases.count acc)
          = xs.push v ++ ws.toArray := by
        change (xs.push v ++ ws.toArray).shrink _ = _
        have size : (xs.push v ++ ws.toArray).size = Γ.length + 1 + Cases.count acc := by
          simp only [Array.size_append,Array.size_push,List.size_toArray,len,count]
        rw [← size]
        exact Array.toList_inj.mp (by simp)
      refine jumpAt entry.bound entry.op entry.arity same ?_
      cases i with
      | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
      | succ i =>
        exact Realizes.memo (P := out.rep (contextAt env p)) (by rwa [countCall_constants,countCall_memo])
          ⟨entry.bound,entry.op⟩ (fun d s h => ready _ _ fields s h d) out.independent

theorem nextArm {base : Array Value} {σ : Locals}
    (limit : EnoughBytes (contextAt env p)) (frame : Slots (contextAt env p) p (args Γ acc k) base σ)
    (obs : Observes (context env) t (σ.read b))
    (red : ∀ σ : Locals, Reduces (context env) (σ.read b) ((σ.bind (.bvar (Cases.count acc+k.index))).read step))
    (rhs : NatCode (contextAt env p) p (delayed acc out :: args Γ acc k) y step out)
    (ready : ∀ i w, Produced p w.constants w.memo →
      Realizes (Remember p ((delayed acc out).rep (contextAt env p) p)) w
        (eval p i base (History.Below.child Γ (Cases.count acc+k.index) again))
        (σ.subst (Cases.count acc+k.index)))
    (valid : Produced p s.constants s.memo) :
    Realizes (Remember p (out.rep (contextAt env p))) s
      (eval p d base (.letE (History.Below.child Γ (Cases.count acc+k.index) again) y)) t := by
  refine observe (c := contextAt env p) obs (Realizes.expand ?_ (red σ))
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    rw [eval_letE]
    apply Realizes.tick
    refine Realizes.bind (ready d _ valid) (fun _ => NoRefuel.eval _ _ _ _) ?_
    intro z u rel
    exact rhs.sound limit (frame.pushParameter (s := u) (slot := delayed acc out) (σ.read_closed _) rfl rel.1) d u rel.2

theorem first (xs : Array Value) (v : Value) (w : List Value) (h : xs.size = Γ.length) :
    (xs.push v ++ w.toArray)[Γ.length]! = v := by
  rw [← h,getElem!_def,Array.getElem?_append_left (by simp),Array.getElem?_push_size]

theorem enter (v : Value) (slots : Slots (contextAt env p) p Γ xs ρ)
    (ch : Closed t) {ws us} (arg : RecordFields (contextAt env p) (acc.reps (contextAt env p)) ws us) (s : Store) :
    ∃ σ, Slots (contextAt env p) p (frame Γ acc) (xs.push v ++ ws.toArray) σ ∧
      parent (Cases.count acc) σ = ρ ∧ σ.subst (Cases.count acc) = t ∧ values (Cases.count acc) σ = us := by
  obtain ⟨σ,slots,drop,eq⟩ := Cases.pushWith (methods := true) (fun _ => rfl) s
    (ignoreMajor slots v ch s) arg
  refine ⟨σ,slots,?_,?_,eq⟩
  · rw [parent,drop]; rfl
  · simpa only [Cases.drop,Nat.zero_add,Locals.push,Soundness.push] using congrArg (fun τ => τ.subst 0) drop

-- Empty spines cannot reach a recursive call. Dispatch still propagates
-- a stuck scrutinee instead of replacing it by a successful base case.
def nilBody (Γ : List Slot) (x : Code) :=
  Code.cases ``List (.var Γ.length) #[``List.nil] #[x]

theorem nilReady {α : Expr} {elem : ScalarType}
    (view : HasFields p) (limit : EnoughBytes (contextAt env p))
    (slots : Slots (contextAt env p) p Γ xs ρ)
    (laws : BRec.Accumulator.Laws (context env) go (Cases.count acc) BRec.list)
    (meth : NilMethod env α f (Cases.count acc))
    (base : NatCode (contextAt env p) p (frame Γ acc) x meth.start out)
    {v : Value} (cl : Closed t)
    (major : ((ScalarType.emptyList elem).rep (contextAt env p)).holds (v,s) t) :
    Ready (contextAt env p) p acc out (xs.push v) (nilBody Γ x)
      (BRec.Accumulator.recur go true (ρ.read m) (ρ.read f) t BRec.list (ρ.read α)) := by
  intro w u arg r valid d
  rcases major with ⟨vs,hv,us,ret,fields⟩ | ⟨why,eq⟩
  · have eq : vs = #[] ∧ us = [] := by
      cases fields with
      | nil => simp_all
    obtain ⟨rfl,rfl⟩ := eq
    change v = Value.ctor ``List.nil 0 #[] at hv
    subst v
    refine dispatchSlot view (first _ _ w slots.size) (by intro i h; cases h) valid ?_
    intro j z ok
    refine .inl ⟨⟨``List.nil,0,.nil⟩,#[],.direct rfl,rfl,?_⟩
    rw [Array.append_empty]
    have empty : Closed (.const ``PUnit.unit 1) := fun _ _ => rfl
    obtain ⟨σ,frame,old,hist,vals⟩ := enter (packList []) slots empty arg r
    have result := meth.init σ
    rw [old,hist,vals] at result
    have src := laws.nil true (ρ.read_closed m) (ρ.read_closed f) cl
      (sizes arg).2.2 ((sizes arg).2.1.trans (reps_length ..)) (ρ.read_closed α) ret
    exact observe (c := contextAt env p) (fun _ hv => src (result hv))
      (base.sound limit frame j z ok)
  · change v = .stuck why at eq
    subst v
    exact dispatchSlot view (first _ _ w slots.size) (by intro i h; cases h) valid
      (fun _ _ _ => .inr ⟨why,rfl⟩)

theorem run {target : Code} (nz : Cases.count acc ≠ 0) (view : HasFields p) (limit : EnoughBytes (contextAt env p))
    (slots : Slots (contextAt env p) p Γ xs ρ)
    (link : Loop.Link p id Γ (.lam (Cases.count acc) target))
    (sat : Saturated p Γ (Cases.count acc) (loop k Γ again (Cases.count acc) x y) target)
    (can : History.Supported env p Γ k id go again)
    (laws : BRec.Accumulator.Laws (context env) go (Cases.count acc) k.scheme)
    (meth : Step env k f (Cases.count acc))
    (red : ∀ σ : Locals, Reduces (context env) (σ.read meth.body) ((σ.bind (.bvar (Cases.count acc+k.index))).read step))
    (base : NatCode (contextAt env p) p (frame Γ acc) x meth.start out)
    (rhs : NatCode (contextAt env p) p (delayed acc out :: args Γ acc k) y step out)
    {v : Value} (root : Bool) (cl : Closed t)
    (major : (k.type.rep (contextAt env p)).holds (v,s) t) :
    History.Below.Complete env p xs v (.more acc (.data out)) (.lam (Cases.count acc) target)
      (BRec.Accumulator.recur go root (ρ.read m) (ρ.read f) t k.scheme (k.param ρ))
      (BRec.history go (ρ.read m) (ρ.read f) t (k.param ρ)) k Γ id go := by
  have hm := ρ.read_closed m
  have hf := ρ.read_closed f
  have empty : Closed (.const ``PUnit.unit 1) := fun _ _ => rfl
  have stuck (why : Name) (eq : v = .stuck why) :
      History.Below.Complete env p xs v (.more acc (.data out)) (.lam (Cases.count acc) target)
        (BRec.Accumulator.recur go root (ρ.read m) (ρ.read f) t k.scheme (k.param ρ))
      (BRec.history go (ρ.read m) (ρ.read f) t (k.param ρ)) k Γ id go := by
    subst v
    refine History.Below.complete slots.size view link (by intro i h; cases h)
      (fun _ _ => ⟨.inr ⟨_,rfl⟩, fun _ _ _ _ _ => .inr ⟨_,rfl⟩⟩) (packMethod nz slots.size sat ?_)
    intro w u arg r valid d
    exact dispatchSlot view (first _ _ w slots.size) (by intro i h; cases h) valid
      (fun _ _ _ => .inr ⟨why,rfl⟩)
  cases k with
  | nat =>
    rcases major with ⟨i,eq,bound,ret⟩ | ⟨why,eq⟩
    · change v = .nat i at eq
      subst v
      clear stuck
      induction i generalizing root t with
      | zero =>
        refine History.Below.last (row := ⟨``Nat.zero,0,.nil⟩) slots.size view link (by intro i h; cases h)
          (.nat rfl (by rw [view];rfl) (by simp [Kind.names,List.idxOf?_toArray,List.idxOf?_cons]))
          rfl rfl
          (fun eq => let pair := eq.zeroFields laws.start hm hf cl ret; ⟨_,_,pair.first,pair.second,pair.ret⟩)
          (packMethod nz slots.size sat ?_)
        intro w u arg r valid d
        refine dispatchSlot view (first _ _ w slots.size) (by intro i h; cases h) valid ?_
        intro j z ok
        refine .inl ⟨⟨``Nat.zero,0,.nil⟩,#[],.nat rfl ?_ ?_,rfl,?_⟩
        · rw [view]; rfl
        · simp [Kind.names,List.idxOf?_toArray,List.idxOf?_cons]
        rw [Array.append_empty]
        obtain ⟨σ,frame,old,hist,vals⟩ := enter (.nat 0) slots empty arg r
        have result := meth.init σ
        rw [old,hist,vals] at result
        have src := laws.empty root hm hf cl (sizes arg).2.2 ((sizes arg).2.1.trans (reps_length ..)) ret
        exact observe (c := contextAt env p) (fun _ hv => src (result hv))
          (base.sound limit frame j z ok)
      | succ i ih =>
        let n := Spec.Term.lit (.natVal i)
        have cn : Closed n := fun _ _ => rfl
        have hc := laws.start.history_closed hm hf cn
        have lo := bounded_of_le bound (Nat.le_succ i)
        have prev := ih false cn lo ⟨1,rfl⟩
        refine History.Below.complete slots.size view link (by intro i h; cases h) ?_ (packMethod nz slots.size sat ?_)
        · intro a stop sk eq
          exact History.Below.follow (row := ⟨``Nat.succ,1,.nil⟩) (fields := #[.nat i]) slots.size sk
            (eq.succFields laws.start hm hf cl ret)
            (.nat rfl (by rw [view];rfl) (by simp [Kind.names,List.idxOf?_toArray,List.idxOf?_cons]))
            rfl rfl rfl (prev.2 rfl sk eq)
        intro w u arg r valid d
        refine dispatchSlot view (first _ _ w slots.size) (by intro i h; cases h) valid ?_
        intro j z ok
        refine .inl ⟨⟨``Nat.succ,1,.nil⟩,#[.nat i],.nat rfl ?_ ?_,rfl,?_⟩
        · rw [view]; rfl
        · simp [Kind.names,List.idxOf?_toArray,List.idxOf?_cons]
        let v := Value.nat (i+1)
        obtain ⟨σ,frame,old,hist,vals⟩ := enter v slots hc arg r
        have result := meth.update σ i limit bound
        rw [old,hist,vals] at result
        have frame := frame.pushTerm
          (ty := .nat) (s := r) cn (.inl ⟨_,rfl,lo,1,rfl⟩)
        rw [Array.push_eq_append (as := xs.push v ++ w.toArray)] at frame
        have src := laws.full root hm hf cl (sizes arg).2.2 ((sizes arg).2.1.trans (reps_length ..)) ret
        refine nextArm (again := again) limit frame (fun _ hv => src (result hv)) red rhs ?_ ok
        intro depth state valid
        obtain ⟨stop,seek,eq⟩ := can
        have len : w.toArray.size = Cases.count acc := (sizes arg).1.trans (reps_length ..)
        change Realizes _ _ _ (σ.subst (Cases.count acc))
        rw [hist,Array.append_assoc]
        refine History.Below.access (v := v) (offset := Cases.count acc + 1)
          (fields := w.toArray ++ #[.nat i]) (z := .nat i) slots.size seek
          (by omega) ?_ ?_ (prev.2 rfl seek eq) valid
        · rw [Array.size_append,len]; rfl
        · rw [Array.getElem?_append_right (by omega),len]
          simp
    · exact stuck why eq
  | list α elem packed =>
    have ha := ρ.read_closed α
    rcases History.listView (elem := elem) (packed := packed) major with ⟨vs,rest,layout,plain,sp⟩ | why
    case inr => exact stuck _ why.choose_spec
    clear stuck major
    induction layout generalizing root t with
    | blocked why =>
      refine History.Below.complete slots.size view link (by intro i h; cases h)
        (fun _ _ => ⟨.inr ⟨_,rfl⟩, fun _ _ _ _ _ => .inr ⟨_,rfl⟩⟩) (packMethod nz slots.size sat ?_)
      intro w u arg r valid d
      exact dispatchSlot view (first _ _ w slots.size) (by intro i h; cases h) valid
        (fun _ _ _ => .inr ⟨why,rfl⟩)
    | nil =>
      cases sp s with
      | nil ret =>
        refine History.Below.last (row := ⟨``List.nil,0,.nil⟩) slots.size view link (by intro i h; cases h)
          (.direct rfl) rfl rfl
          (fun eq => let pair := eq.nilFields laws.start hm hf cl ha (.of_gives ret); ⟨_,_,pair.first,pair.second,pair.ret⟩)
          (packMethod nz slots.size sat ?_)
        intro w u arg r valid d
        refine dispatchSlot view (first _ _ w slots.size) (by intro i h; cases h) valid ?_
        intro j z ok
        refine .inl ⟨⟨``List.nil,0,.nil⟩,#[],.direct rfl,rfl,?_⟩
        rw [Array.append_empty]
        obtain ⟨σ,frame,old,hist,vals⟩ := enter (packList []) slots empty arg r
        have result := meth.init σ
        rw [old,hist,vals] at result
        have src := laws.nil root hm hf cl (sizes arg).2.2 ((sizes arg).2.1.trans (reps_length ..)) ha (.of_gives ret)
        exact observe (c := contextAt env p) (fun _ hv => src (result hv))
          (base.sound limit frame j z ok)
    | @cons head tail v suffix _ hit rem ih =>
      cases sp s with
      | @cons _ _ _ _ h n hh ch cn ret rest =>
        have prev := ih false cn (plain.tail hit) (BRec.restateList rest)
        refine History.Below.complete slots.size view link (by intro i h; cases h; cases hit) ?_ (packMethod nz slots.size sat ?_)
        · intro a stop sk eq
          exact History.Below.follow (row := ⟨``List.cons,1,.nil⟩) (fields := #[head,suffix]) slots.size sk
            (eq.consFields laws.start hm hf cl ha ch cn (.of_gives ret))
            (.cons view hit) rfl rfl rfl (prev.2 rfl sk eq)
        intro w u arg r valid d
        refine dispatchSlot view (first _ _ w slots.size) (by intro i h; cases h; cases hit) valid ?_
        intro j z ok
        refine .inl ⟨⟨``List.cons,1,.nil⟩,#[head,suffix],.cons view hit,rfl,?_⟩
        have hc := laws.start.history_closed hm hf cn (ρ.read α) ha
        obtain ⟨σ,frame,old,hist,vals⟩ := enter v slots hc arg r
        have result := meth.update σ h n ch cn
        rw [old,hist,vals] at result
        have frame := (History.pushItem (elem := elem) frame ch hh).pushTerm (ty := History.listType elem packed) (s := r) cn
            ((plain.tail hit).rep rem (BRec.restateList rest))
        rw [Array.push_eq_append (as := (xs.push v ++ w.toArray).push head),
          Array.push_eq_append (as := xs.push v ++ w.toArray),Array.append_assoc] at frame
        have src := laws.cons root hm hf cl (sizes arg).2.2 ((sizes arg).2.1.trans (reps_length ..)) ha ch cn (.of_gives ret)
        refine nextArm (again := again) limit frame (fun _ hv => src (result hv)) red rhs ?_ ok
        intro depth state valid
        obtain ⟨stop,seek,eq⟩ := can
        have len : w.toArray.size = Cases.count acc := (sizes arg).1.trans (reps_length ..)
        change Realizes _ _ _ (σ.subst (Cases.count acc))
        rw [hist,Array.append_assoc]
        refine History.Below.access (v := v) (offset := Cases.count acc + 2)
          (fields := w.toArray ++ #[head,suffix]) (z := suffix) slots.size seek
          (by omega) ?_ ?_ (prev.2 rfl seek eq) valid
        · rw [Array.size_append,len]; rfl
        · rw [Array.getElem?_append_right (by omega),len]
          simp

end Lean.Kernel.VM.Core.Accumulator
