/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Function
import all Lean.Kernel.VM.Refinement.Callback
import all Lean.Kernel.VM.Refinement.Uncurry
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Record
import all Lean.Kernel.VM.Refinement.Constructor
import all Lean.Kernel.VM.Refinement.Link
import all Lean.Kernel.VM.Refinement.Ignored
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Spec

import all Lean.Kernel.VM.Core.Dispatch
import all Lean.Kernel.VM.Core.Jump
import all Lean.Kernel.VM.Core.LoopProofs
import all Lean.Kernel.VM.Core.Layout
import all Lean.Kernel.VM.Core.Eliminator
import all Lean.Kernel.VM.Refinement.Closure

/-! A function on a binary tree stores its recursion history as one closure.
The selector chooses a child. Only that subtree is evaluated. -/

namespace Lean.Kernel.VM.Core.Tree
open Lean Refinement

def chooseAt (id other dst i j endSlot : Nat) :=
  Code.cases ``Nat (.var endSlot) #[``Nat.zero,``Nat.succ]
    #[.jump id #[(dst,i)],.jump other #[(dst,j)]]

def choose (id : Nat) := chooseAt id id

def jump (id dst first : Nat) :=
  choose id dst first (first+1) (first+2)

def IsIndex (c : Refinement.Context) (i : Nat) : ValueRep c where
  holds v _ := v.1 = .nat i
  expand _ _ _ _ h := h

variable {env : Decls} {p : Program} {Γ : List Slot} {xs vs : Array Value}
  {out : MethodResult} {body : Code} {id : Nat} {s : Store} {v lv rv : Value}

def Ready (env : Decls) (p : Program) (xs : Array Value) (x : Value)
    (out : MethodResult) (body : Code) (t : Spec.Term) : Prop :=
  ∀ d (s : Store), Produced p s.constants s.memo →
    Realizes (Remember p (out.rep (contextAt env p) p)) s (eval p d (xs.push x) body) t

theorem runJump {z : Value} {t : Spec.Term} {i d : Nat}
    (len : xs.size = Γ.length) (link : Loop.Link p id Γ body)
    (next : Ready env p xs z out body t)
    (arg : (xs.push v ++ vs)[i]! = z) (valid : Produced p s.constants s.memo) :
    Realizes (Remember p (out.rep (contextAt env p) p)) s
      (eval p d (xs.push v ++ vs) (.jump id #[(Γ.length,i)])) t := by
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    refine jumpAt (ys := xs.push z) link.bound link.op link.arity ?_ ?_
    · simp only [moveSlots, ← Array.forIn_toList, List.forIn_cons, List.forIn_nil,
        pure_bind, Id.run_pure,arg,← len]
      exact Loop.update xs vs v z
    exact next d _ (by rwa [countCall_constants,countCall_memo])

theorem single {t : Spec.Term} {i : Nat} {ws : List Value} {z : Value}
    (len : xs.size = Γ.length) (link : Loop.Link p id Γ body)
    (value : ws[i]? = some z) (child : Ready env p xs z out body (.proj ``PProd 0 t)) :
    ((Slot.child out).rep (contextAt env p) p).holds
      (.fn 1 (.jump id #[(Γ.length,Γ.length+1+i)]) (xs.push v ++ ws.toArray),s) t := by
  intro d u valid
  refine Realizes.applySaturated (xs := #[.nat 0]) (by simp) ?_
  intro k
  rw [Array.append_assoc]
  apply runJump len link child _ valid
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp value
  rw [← len,getElem!_pos,Array.getElem_append_right] <;> simp <;> try omega
  exact List.getElem_append_left lt

theorem chooseReady {first second other : Nat} {otherBody : Code}
    {out : Nat → MethodResult} {target : Nat → Spec.Term}
    (lpos : vs[first]? = some lv) (rpos : vs[second]? = some rv) (view : HasFields p) (len : xs.size = Γ.length)
    (link : Loop.Link p id Γ body) (right : Loop.Link p other Γ otherBody)
    (l : Ready env p xs lv (out 0) body (target 0))
    (r : Ready env p xs rv (out 1) otherBody (target 1)) :
    ∀ i : Nat, i < 2 → ∀ d (u : Store), Produced p u.constants u.memo →
      Realizes (Remember p ((out i).rep (contextAt env p) p)) u
        (Lean.Kernel.VM.apply p d (.fn 1 (chooseAt id other Γ.length (Γ.length+1+first) (Γ.length+1+second)
          (Γ.length+1+vs.size)) (xs.push v ++ vs)) #[.nat i]) (target i) := by
  intro i hi d u valid
  refine Realizes.applySaturated (xs := #[.nat i]) (by simp) ?_
  intro k
  rw [← show (out i).slot.rep (contextAt env p) p = (out i).rep (contextAt env p) p by cases out i <;> rfl]
  refine dispatchVia (R := IsIndex (contextAt env p) i) (u := .stuck) view u ?_ ?_
  · cases k with
    | zero => rw [demand.eq_def]; exact fun live => False.elim (live rfl)
    | succ k =>
      have idx : (xs.push v ++ vs ++ #[Value.nat i])[Γ.length+1+vs.size]! = .nat i := by
        rw [← len,getElem!_pos,Array.getElem_append_right] <;> simp <;> omega
      rw [demand.eq_def]
      simp only [idx]
      exact fun _ => ⟨rfl,valid⟩
  intro x w eq after
  change x = .nat i at eq
  subst x
  match i with
  | 0 =>
    refine .inl ⟨⟨``Nat.zero,0,.nil⟩,#[],.nat rfl (by rw [view];rfl)
      (by simp [List.idxOf?_toArray,List.idxOf?_cons]),rfl,?_⟩
    rw [Array.append_empty,Array.append_assoc,show (out 0).slot.rep (contextAt env p) p = (out 0).rep (contextAt env p) p by cases out 0 <;> rfl]
    apply runJump len link l _ after
    obtain ⟨bound,rfl⟩ := Array.getElem?_eq_some_iff.mp lpos
    rw [← len,getElem!_pos,Array.getElem_append_right] <;> simp <;> try omega
    rw [Array.getElem_push_lt bound]
  | 1 =>
    refine .inl ⟨⟨``Nat.succ,1,.nil⟩,#[.nat 0],.nat rfl (by rw [view];rfl)
      (by simp [List.idxOf?_toArray,List.idxOf?_cons]),rfl,?_⟩
    rw [Array.append_assoc,Array.append_assoc,show (out 1).slot.rep (contextAt env p) p = (out 1).rep (contextAt env p) p by cases out 1 <;> rfl]
    apply runJump len right r _ after
    obtain ⟨bound,rfl⟩ := Array.getElem?_eq_some_iff.mp rpos
    rw [← len,getElem!_pos,Array.getElem_append_right] <;> simp <;> try omega
    exact Array.getElem_append_left bound
  | _+2 => omega

theorem selectAt {t : Spec.Term} {first second : Nat}
    (lpos : vs[first]? = some lv) (rpos : vs[second]? = some rv) (view : HasFields p) (len : xs.size = Γ.length)
    (link : Loop.Link p id Γ body)
    (l : Ready env p xs lv out body (.proj ``PProd 0 (.proj ``PProd 0 t)))
    (r : Ready env p xs rv out body (.proj ``PProd 0 (.proj ``PProd 1 t))) :
    ((Slot.children out).rep (contextAt env p) p).holds
      (.fn 1 (choose id Γ.length (Γ.length+1+first) (Γ.length+1+second) (Γ.length+1+vs.size)) (xs.push v ++ vs),s) t := by
  exact chooseReady (out := fun _ => out) (target := fun i => .proj ``PProd 0 (.proj ``PProd i t))
    lpos rpos view len link link l r

theorem select {t : Spec.Term} (view : HasFields p) (len : xs.size = Γ.length)
    (link : Loop.Link p id Γ body)
    (l : Ready env p xs lv out body (.proj ``PProd 0 (.proj ``PProd 0 t)))
    (r : Ready env p xs rv out body (.proj ``PProd 0 (.proj ``PProd 1 t))) :
    ((Slot.children out).rep (contextAt env p) p).holds
      (.fn 1 (jump id Γ.length (Γ.length+1+vs.size)) (xs.push v ++ (vs ++ #[lv,rv])),s) t := by
  have lpos : (vs ++ #[lv,rv])[vs.size]? = some lv := by simp
  have rpos : (vs ++ #[lv,rv])[vs.size+1]? = some rv := by simp
  simpa only [jump,Array.size_append,show #[lv,rv].size = 2 from rfl,Nat.add_assoc] using
    selectAt (v := v) (s := s) lpos rpos view len link l r

end Lean.Kernel.VM.Core.Tree
