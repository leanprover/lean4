/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Dispatch
import all Lean.Kernel.VM.Core.Eliminator
import all Lean.Kernel.VM.Core.Layout
import all Lean.Kernel.VM.Core.LoopProofs
import all Lean.Kernel.VM.Core.HistoryMethod
import all Lean.Kernel.VM.Core.HistoryProofs
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.ChunkRead
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Uncurry
import all Lean.Kernel.VM.Refinement.ListItem
import all Lean.Kernel.VM.Refinement.BRec
import all Lean.Kernel.VM.Refinement.BRecHead
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.ArrayOpsProofs

import all Lean.Kernel.VM.Core.HistoryRun
import all Lean.Kernel.VM.Core.TreeJump
import all Lean.Kernel.VM.Core.AccumulatorRun
import all Lean.Kernel.VM.Refinement.Predecessor

/-!
Projecting the result of a mutual recursion selects a loop. A recursive
projection jumps to the selected loop on the predecessor. No arm constructs
a pair of recursive results.
-/

namespace Lean.Kernel.VM.Core.History.Mutual
open Lean Refinement Derive
open Soundness (Closed)

structure Arm where
  ty : MethodResult
  base : Code
  step : Code

structure Pair where
  left : Arm
  right : Arm

def Pair.get (pair : Pair) (i : Nat) := if i = 0 then pair.left else pair.right
def Pair.slot (pair : Pair) : Slot := Slot.siblings pair.left.ty pair.right.ty

def transfer (k : Kind) (Γ : List Slot) (id : Nat) :=
  let pos := Γ.length + k.index
  Tree.chooseAt id (id+1) Γ.length pos pos (pos+1)

def Pair.body (pair : Pair) (k : Kind) (Γ : List Slot) (id i : Nat) :=
  let arm := pair.get i
  Code.cases k.ind (.var Γ.length) k.names
    #[arm.base,.letE (.lam 1 (transfer k Γ id)) arm.step]

variable {env : Decls} {p : Program} {Γ : List Slot} {xs : Array Value}
  {ρ : Locals} {k : Kind} {go : Pattern} {m f a b step : Expr}
  {id d : Nat} {s : Store} {pair : Pair} {t : Spec.Term}

structure Checked (env : Decls) (p : Program) (Γ : List Slot)
    (k : Kind) (id : Nat) (pair : Pair) (a step : Expr) (i : Nat) : Prop where
  link : Loop.Link p (id+i) Γ (pair.body k Γ id i)
  base : Parameter (contextAt env p) p (.ignored :: Γ)
    (pair.get i).base (.proj ``PProd i a) (pair.get i).ty.slot
  stepCode : Parameter (contextAt env p) p (pair.slot :: k.args Γ)
    (pair.get i).step (.proj ``PProd i step) (pair.get i).ty.slot

def Ready (env : Decls) (p : Program) (xs : Array Value) (Γ : List Slot)
    (k : Kind) (id : Nat) (pair : Pair) (v : Value) (t : Spec.Term) : Prop :=
  ∀ i, i < 2 → Tree.Ready env p xs v (pair.get i).ty
    (pair.body k Γ id i) (.proj ``PProd i t)

theorem nextArm {v tl : Value} {fields : Array Value} {σ : Locals}
    (view : HasFields p) (limit : EnoughBytes (contextAt env p))
    (slots : Slots (contextAt env p) p Γ xs ρ)
    (frame : Slots (contextAt env p) p (k.args Γ) (xs.push v ++ fields) σ)
    (pos : fields[k.index - 1]? = some tl) (count : fields.size = k.index)
    (checked : ∀ i, i < 2 → Checked env p Γ k id pair a step i)
    (obs : Observes (context env) t (σ.read b))
    (red : ∀ σ : Locals, Reduces (context env) (σ.read b) ((σ.bind (.bvar k.index)).read step))
    (child : Ready env p xs Γ k id pair tl (σ.read (previous k.index)))
    (i : Nat) (hi : i < 2) (valid : Produced p s.constants s.memo) :
    Realizes (Remember p ((pair.get i).ty.slot.rep (contextAt env p) p)) s
      (eval p d (xs.push v ++ fields) (.letE (.lam 1 (transfer k Γ id)) (pair.get i).step))
      (.proj ``PProd i t) := by
  refine Realizes.expand ?_ ((obs.project ``PProd i).trans ((red σ).project ``PProd i))
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    rw [eval_letE]
    apply Realizes.tick
    have result : Realizes (Remember p (pair.slot.rep (contextAt env p) p)) (debit s)
        (eval p d (xs.push v ++ fields) (.lam 1 (transfer k Γ id))) (σ.subst k.index) := by
      cases d with
      | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
      | succ d =>
        rw [eval.eq_def]
        apply Realizes.tick
        refine fun _ => ⟨?_,valid⟩
        have ready := Tree.chooseReady (out := fun j => (if j = 0 then pair.left.ty else pair.right.ty))
          (target := fun j => .proj ``PProd j (σ.read (previous k.index)))
          (v := v) pos pos view slots.size (checked 0 (by decide)).link (checked 1 (by decide)).link
          (child 0 (by decide)) (child 1 (by decide))
        have positive : k.index > 0 := by cases k <;> simp [Kind.index]
        rw [count,show Γ.length+1+(k.index-1) = Γ.length+k.index by omega,
          show Γ.length+1+k.index = Γ.length+k.index+1 by omega] at ready
        exact ready
    refine Realizes.bind result (fun _ => NoRefuel.eval _ _ _ _) ?_
    intro z u rel
    exact (checked i hi).stepCode.sound limit
      (frame.pushParameter (slot := pair.slot) (s := u) (σ.read_closed _) rfl rel.1) d u rel.2

theorem old (slots : Slots (contextAt env p) p Γ xs ρ) (v : Value) :
    (xs.push v)[Γ.length]! = v := by
  rw [← slots.size,getElem!_def,Array.getElem?_push_size]

theorem run (view : HasFields p) (limit : EnoughBytes (contextAt env p))
    (slots : Slots (contextAt env p) p Γ xs ρ)
    (start : BRec.Rules (context env) go k.scheme.root k.scheme)
    (recur : BRec.Rules (context env) go (BRec.child go) k.scheme)
    (meth : Method (context env) f a b k)
    (red : ∀ σ : Locals, Reduces (context env) (σ.read b) ((σ.bind (.bvar k.index)).read step))
    (checked : ∀ i, i < 2 → Checked env p Γ k id pair a step i)
    {v : Value} (root : Bool) (cl : Closed t)
    (major : (k.type.rep (contextAt env p)).holds (v,s) t) :
    Ready env p xs Γ k id pair v (task k go m f ρ root t) := by
  have hm := ρ.read_closed m
  have hf := ρ.read_closed f
  have empty : Closed (.const ``PUnit.unit 1) := fun _ _ => rfl
  have stuck (why : Name) (eq : v = .stuck why) :
      Ready env p xs Γ k id pair v (task k go m f ρ root t) := by
    subst v
    intro i hi d u valid
    exact Accumulator.dispatchMethod (result := (pair.get i).ty) view (old slots _) (by intro i h; cases h) valid
      (fun _ _ _ => .inr ⟨why,rfl⟩)
  have rule (r : Bool) : BRec.Rules (context env) go
      (if r then k.scheme.root else BRec.child go) k.scheme := by split <;> assumption
  have path (r : Bool) : (if r then k.scheme.root else BRec.child go) = k.scheme.root ∨
      (if r then k.scheme.root else BRec.child go) = BRec.child go := by split <;> simp
  cases k with
  | nat =>
    change BRec.Method _ _ _ _ at meth
    rcases major with ⟨j,eq,bound,ret⟩ | why
    case inr => exact stuck _ why.choose_spec
    change v = .nat j at eq
    subst v
    clear stuck
    induction j generalizing root t with
    | zero =>
      intro i hi d u valid
      refine Accumulator.dispatchMethod (result := (pair.get i).ty) view (old slots _) (by intro i h; cases h) valid ?_
      intro j z ok
      refine .inl ⟨⟨``Nat.zero,0,.nil⟩,#[],.nat rfl ?_ ?_,rfl,?_⟩
      · rw [view]; rfl
      · simp [Kind.names,List.idxOf?_toArray,List.idxOf?_cons]
      rw [Array.append_empty]
      have obs : Observes (context env) (task .nat go m f ρ root t) ((ρ.push _ empty).read a) :=
        fun _ hv => (rule root).observeZero hm hf cl ret (meth.zero ρ _ empty hv)
      exact Realizes.expand ((checked i hi).base.sound limit (ignoreMajor slots (.nat 0) empty z) j z ok)
        (obs.project ``PProd i)
    | succ j ih =>
      intro i hi d u valid
      refine Accumulator.dispatchMethod (result := (pair.get i).ty) view (old slots _) (by intro i h; cases h) valid ?_
      intro n z ok
      refine .inl ⟨⟨``Nat.succ,1,.nil⟩,#[.nat j],.nat rfl ?_ ?_,rfl,?_⟩
      · rw [view]; rfl
      · simp [Kind.names,List.idxOf?_toArray,List.idxOf?_cons]
      let val := Spec.Term.lit (.natVal j)
      have cv : Closed val := fun _ _ => rfl
      have hc := (rule root).history_closed hm hf cv
      have small := bounded_of_le bound (Nat.le_succ j)
      have frame := (ignoreMajor slots (.nat (j+1)) hc z).pushTerm (ty := .nat) (s := z) cv
        (.inl ⟨_,rfl,small,1,rfl⟩)
      rw [Array.push_eq_append (as := xs.push (.nat (j+1)))] at frame
      refine nextArm (k := .nat) (tl := .nat j) view limit slots frame rfl rfl checked
        (fun _ hv => (rule root).observeStep hm hf cl ret (path root)
          (meth.succ ρ _ hc j limit bound hv)) red ?_ i hi ok
      have prev := ih false cv small ⟨1,rfl⟩
      unfold task at prev
      rw [ite_eq_right (by decide),recur.taskChild _ _ _ _] at prev
      exact prev
  | list α elem packed =>
    change BRec.ListMethod _ α _ _ _ at meth
    have ha := ρ.read_closed α
    rcases listView (elem := elem) (packed := packed) major with ⟨vs,r,layout,plain,sp⟩ | why
    case inr => exact stuck _ why.choose_spec
    clear stuck major
    induction layout generalizing root t with
    | blocked why =>
      intro i hi d u valid
      exact Accumulator.dispatchMethod (result := (pair.get i).ty) view (old slots _) (by intro i h; cases h) valid
        (fun _ _ _ => .inr ⟨why,rfl⟩)
    | nil =>
      cases sp s with
      | nil ret =>
        intro i hi d u valid
        refine Accumulator.dispatchMethod (result := (pair.get i).ty) view (old slots _) (by intro i h; cases h) valid ?_
        intro j z ok
        refine .inl ⟨⟨``List.nil,0,.nil⟩,#[],.direct rfl,rfl,?_⟩
        rw [Array.append_empty]
        have obs : Observes (context env) (task (.list α elem packed) go m f ρ root t)
            ((ρ.push _ empty).read a) :=
          fun _ hv => (rule root).observeNil hm hf ha cl (.of_gives ret) (meth.nil ρ _ empty hv)
        exact Realizes.expand ((checked i hi).base.sound limit (ignoreMajor slots (packList []) empty z) j z ok)
          (obs.project ``PProd i)
    | @cons head tail v suffix _ hit rem ih =>
      cases sp s with
      | @cons _ _ _ _ h n hh ch cn ret rest =>
        intro i hi d u valid
        refine Accumulator.dispatchMethod (result := (pair.get i).ty) view (old slots _) (by intro i h; cases h; cases hit) valid ?_
        intro j z ok
        refine .inl ⟨⟨``List.cons,1,.nil⟩,#[head,suffix],.cons view hit,rfl,?_⟩
        have hc := (rule root).history_closed hm hf cn (ρ.read α) ha
        have frame := (pushItem (elem := elem) (ignoreMajor slots v hc z) ch hh).pushTerm
          (ty := listType elem packed) (s := z) cn ((plain.tail hit).rep rem (BRec.restateList rest))
        rw [Array.push_eq_append (as := (xs.push v).push head),
          Array.push_eq_append (as := xs.push v),Array.append_assoc] at frame
        refine nextArm (k := .list α elem packed) (tl := suffix) view limit slots frame rfl rfl checked
          (fun _ hv => (rule root).observeCons hm hf ha cl ch cn (.of_gives ret) (path root)
            (meth.cons ρ _ h n hc ch cn hv)) red ?_ i hi ok
        have prev := ih false cn (plain.tail hit) (BRec.restateList rest)
        unfold task at prev
        rw [ite_eq_right (by decide),recur.taskChild _ _ _ _] at prev
        exact prev

end Lean.Kernel.VM.Core.History.Mutual
