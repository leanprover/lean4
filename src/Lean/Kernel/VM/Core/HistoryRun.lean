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
import all Lean.Kernel.VM.Core.Below
import all Lean.Kernel.VM.Core.TreeJump
import all Lean.Kernel.VM.Core.AccumulatorRun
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

/-! Relate the two arms of a compiled recursion step to the corresponding history equations. -/

namespace Lean.Kernel.VM.Core.History
open Lean Refinement Derive
open Soundness (Closed)

def Method (c : Refinement.Context) (f a b : Expr) : Kind → Prop
  | .nat => BRec.Method c f a b
  | .list α _ _ => BRec.ListMethod c α f a b

variable {env : Decls} {p : Program} {Γ : List Slot} {xs : Array Value}
  {ρ : Locals} {k : Kind} {go : Pattern} {m f a b step : Expr} {out : ScalarType}
  {id d : Nat} {s : Store} {x y : Code} {t u : Spec.Term}

theorem old (slots : Slots (contextAt env p) p Γ xs ρ) (v : Value) :
    (xs.push v)[Γ.length]! = v := by
  rw [← slots.size,getElem!_def,Array.getElem?_push_size]

theorem run {again : Nat} {share : Bool} (view : HasFields p) (limit : EnoughBytes (contextAt env p))
    (slots : Slots (contextAt env p) p Γ xs ρ)
    (link : Loop.Link p id Γ (body k Γ id again share x y))
    (can : Supported env p Γ k id go again)
    (start : BRec.Rules (context env) go k.scheme.root k.scheme)
    (recur : BRec.Rules (context env) go (BRec.child go) k.scheme)
    (meth : Method (context env) f a b k)
    (red : ∀ σ : Locals, Reduces (context env) (σ.read b) ((σ.bind (.bvar k.index)).read step))
    (base : NatCode (contextAt env p) p (.ignored :: Γ) x a out)
    (rhs : NatCode (contextAt env p) p (Slot.below (.data out) 0 :: k.args Γ) y step out)
    {v : Value} (root : Bool) (cl : Closed t)
    (major : (k.type.rep (contextAt env p)).holds (v,s) t) :
    Below.Complete env p xs v (.data out) (body k Γ id again share x y) (task k go m f ρ root t)
      (BRec.history go (ρ.read m) (ρ.read f) t (k.param ρ)) k Γ id go := by
  have hm := ρ.read_closed m
  have hf := ρ.read_closed f
  have empty : Closed (.const ``PUnit.unit 1) := fun _ _ => rfl
  have stuck (why : Name) (eq : v = .stuck why) :
      Below.Complete env p xs v (.data out) (body k Γ id again share x y) (task k go m f ρ root t)
      (BRec.history go (ρ.read m) (ρ.read f) t (k.param ρ)) k Γ id go := by
    subst v
    refine Below.complete slots.size view link (by intro i h; cases h)
      (fun _ _ => ⟨.inr ⟨_,rfl⟩, fun _ _ _ _ _ => .inr ⟨_,rfl⟩⟩) ?_
    apply shareReady link
    intro d u valid
    exact Accumulator.dispatchSlot (out := out) view (old slots _) (by intro i h; cases h) valid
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
      refine Below.last (row := ⟨``Nat.zero,0,.nil⟩) slots.size view link (by intro i h; cases h)
        (.nat rfl (by rw [view];rfl) (by simp [Kind.names,List.idxOf?_toArray,List.idxOf?_cons])) rfl rfl
        (fun eq => let pair := eq.zeroFields start hm hf cl ret; ⟨_,_,pair.first,pair.second,pair.ret⟩) ?_
      apply shareReady link
      intro d u valid
      refine Accumulator.dispatchSlot (out := out) view (old slots _) (by intro i h; cases h) valid ?_
      intro j z ok
      refine .inl ⟨⟨``Nat.zero,0,.nil⟩,#[],.nat rfl ?_ ?_,rfl,?_⟩
      · rw [view]; rfl
      · simp [Kind.names,List.idxOf?_toArray,List.idxOf?_cons]
      rw [Array.append_empty]
      have obs : Observes (context env) (task .nat go m f ρ root t) ((ρ.push _ empty).read a) :=
        fun _ hv => (rule root).observeZero hm hf cl ret (meth.zero ρ _ empty hv)
      exact observe (c := contextAt env p) obs (base.sound limit (ignoreMajor slots (.nat 0) empty z) j z ok)
    | succ j ih =>
      let val := Spec.Term.lit (.natVal j)
      have cv : Closed val := fun _ _ => rfl
      have hc := (rule root).history_closed hm hf cv
      have small := bounded_of_le bound (Nat.le_succ j)
      have prev := ih false cv small ⟨1,rfl⟩
      unfold task at prev
      rw [ite_eq_right (by decide),recur.taskChild _ _ _ _] at prev
      refine Below.complete slots.size view link (by intro i h; cases h) ?_ ?_
      · intro again stop sk eq
        exact Below.follow (row := ⟨``Nat.succ,1,.nil⟩) (fields := #[.nat j]) slots.size sk
          (eq.succFields start hm hf cl ret)
          (.nat rfl (by rw [view];rfl) (by simp [Kind.names,List.idxOf?_toArray,List.idxOf?_cons]))
          rfl rfl rfl (prev.2 rfl sk eq)
      apply shareReady link
      intro d u valid
      refine Accumulator.dispatchSlot (out := out) view (old slots _) (by intro i h; cases h) valid ?_
      intro n z ok
      refine .inl ⟨⟨``Nat.succ,1,.nil⟩,#[.nat j],.nat rfl ?_ ?_,rfl,?_⟩
      · rw [view]; rfl
      · simp [Kind.names,List.idxOf?_toArray,List.idxOf?_cons]
      have frame := (ignoreMajor slots (.nat (j+1)) hc z).pushTerm (ty := .nat) (s := z) cv
        (.inl ⟨_,rfl,small,1,rfl⟩)
      rw [Array.push_eq_append (as := xs.push (.nat (j+1)))] at frame
      refine nextArm (k := .nat) (tl := .nat j) limit slots frame rfl
        (fun _ hv => (rule root).observeStep hm hf cl ret (path root)
          (meth.succ ρ _ hc j limit bound hv)) red rhs prev can rfl ok
  | list α elem packed =>
    change BRec.ListMethod _ α _ _ _ at meth
    have ha := ρ.read_closed α
    rcases listView (elem := elem) (packed := packed) major with ⟨vs,r,layout,plain,sp⟩ | why
    case inr => exact stuck _ why.choose_spec
    clear stuck major
    induction layout generalizing root t with
    | blocked why =>
      refine Below.complete slots.size view link (by intro i h; cases h)
        (fun _ _ => ⟨.inr ⟨_,rfl⟩, fun _ _ _ _ _ => .inr ⟨_,rfl⟩⟩) ?_
      apply shareReady link
      intro d u valid
      exact Accumulator.dispatchSlot (out := out) view (old slots _) (by intro i h; cases h) valid
        (fun _ _ _ => .inr ⟨why,rfl⟩)
    | nil =>
      cases sp s with
      | nil ret =>
        refine Below.last (row := ⟨``List.nil,0,.nil⟩) slots.size view link (by intro i h; cases h)
          (.direct rfl) rfl rfl
          (fun eq => let pair := eq.nilFields start hm hf cl ha (.of_gives ret); ⟨_,_,pair.first,pair.second,pair.ret⟩) ?_
        apply shareReady link
        intro d u valid
        refine Accumulator.dispatchSlot (out := out) view (old slots _) (by intro i h; cases h) valid ?_
        intro j z ok
        refine .inl ⟨⟨``List.nil,0,.nil⟩,#[],.direct rfl,rfl,?_⟩
        rw [Array.append_empty]
        have obs : Observes (context env) (task (.list α elem packed) go m f ρ root t)
            ((ρ.push _ empty).read a) :=
          fun _ hv => (rule root).observeNil hm hf ha cl (.of_gives ret) (meth.nil ρ _ empty hv)
        exact observe (c := contextAt env p) obs (base.sound limit (ignoreMajor slots (packList []) empty z) j z ok)
    | @cons head tail v suffix _ hit rem ih =>
      cases sp s with
      | @cons _ _ _ _ h n hh ch cn ret rest =>
        have prev := ih false cn (plain.tail hit) (BRec.restateList rest)
        unfold task at prev
        rw [ite_eq_right (by decide),recur.taskChild _ _ _ _] at prev
        refine Below.complete slots.size view link (by intro i h; cases h; cases hit) ?_ ?_
        · intro again stop sk eq
          exact Below.follow (row := ⟨``List.cons,1,.nil⟩) (fields := #[head,suffix]) slots.size sk
            (eq.consFields start hm hf cl ha ch cn (.of_gives ret))
            (.cons view hit) rfl rfl rfl (prev.2 rfl sk eq)
        apply shareReady link
        intro d u valid
        refine Accumulator.dispatchSlot (out := out) view (old slots _) (by intro i h; cases h; cases hit) valid ?_
        intro j z ok
        refine .inl ⟨⟨``List.cons,1,.nil⟩,#[head,suffix],.cons view hit,rfl,?_⟩
        have hc := (rule root).history_closed hm hf cn (ρ.read α) ha
        have frame := (pushItem (elem := elem) (ignoreMajor slots v hc z) ch hh).pushTerm
          (ty := listType elem packed) (s := z) cn ((plain.tail hit).rep rem (BRec.restateList rest))
        rw [Array.push_eq_append (as := (xs.push v).push head),
          Array.push_eq_append (as := xs.push v),Array.append_assoc] at frame
        refine nextArm (k := .list α elem packed) (tl := suffix) limit slots frame rfl
          (fun _ hv => (rule root).observeCons hm hf ha cl ch cn (.of_gives ret) (path root)
            (meth.cons ρ _ h n hc ch cn hv)) red rhs prev can rfl ok

end Lean.Kernel.VM.Core.History
