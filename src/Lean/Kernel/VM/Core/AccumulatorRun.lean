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
import all Lean.Kernel.VM.Refinement.Cases
import all Lean.Kernel.VM.Core.Dispatch
import all Lean.Kernel.VM.Core.Jump
import all Lean.Kernel.VM.Core.HistoryProofs
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Spec

/-!
The recursive result is a closure. Applying it moves the predecessor
and its arguments into the corresponding slots of the next frame.
-/

namespace Lean.Kernel.VM.Core.Accumulator
open Lean Refinement
open History (Kind)
open Soundness (Closed)

def slot (acc : FieldTypes) (out : ScalarType) : Slot := Slot.method acc (.data out)

def history (acc : FieldTypes) (out : ScalarType) : Slot :=
  Slot.projected ``PProd 0 (.more acc (.data out))

def frame (Γ : List Slot) (acc : FieldTypes) := Cases.frame (.ignored :: Γ) acc true

def args (Γ : List Slot) (acc : FieldTypes) : Kind → List Slot
  | .nat => .value .nat :: frame Γ acc
  | .list _ elem packed => .value (History.listType elem packed) :: elem.slot :: frame Γ acc

def moves (dst src : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | n+1 => (dst,src) :: moves (dst+1) (src+1) n

def jump (k : Kind) (Γ : List Slot) (id n : Nat) :=
  Code.jump id (moves Γ.length (Γ.length+n+k.index) (n+1)).toArray

def arms (k : Kind) (Γ : List Slot) (id n : Nat) (x y : Code) :=
  #[x,Code.letE (.lam n (jump k Γ id n)) y]

def body (k : Kind) (Γ : List Slot) (id n : Nat) (x y : Code) :=
  Code.cases k.ind (.var Γ.length) k.names (arms k Γ id n x y)

structure Link (p : Program) (id : Nat) (Γ : List Slot) (n : Nat) (body : Code) : Prop where
  bound : id < p.decls.size
  op : p.decls[id]!.op = .body body
  arity : p.decls[id]!.arity = Γ.length+1+n

def Ready (c : Refinement.Context) (p : Program) (acc : FieldTypes) (out : ScalarType) (vs : Array Value)
    (code : Code) (t : Spec.Term) : Prop :=
  ∀ (ws : List Value) (us : List Spec.Term), RecordFields c (acc.reps c) ws us →
    ∀ s, Produced p s.constants s.memo → ∀ d,
    Realizes (Remember p (out.rep c)) s (eval p d (vs ++ ws.toArray) code) (apps t us)

variable {env : Decls} {c : Refinement.Context} {p : Program}
  {Γ : List Slot} {xs : Array Value} {k : Kind} {acc : FieldTypes} {out : ScalarType}
  {id d : Nat} {s : Store} {code : Code} {t u : Spec.Term} {v : Value}

theorem sizes {reps : List (ValueRep c)} {vs : List Value} {us : List Spec.Term}
    (items : RecordFields c reps vs us) :
    vs.length = reps.length ∧ us.length = reps.length ∧ ∀ t ∈ us, Closed t := by
  induction items with
  | nil => simp
  | cons ct _ _ ih => simp [ih.1,ih.2.1,ct]; exact ih.2.2

theorem closure (nz : Cases.count acc ≠ 0) (next : Ready c p acc out xs code t) :
    ((slot acc out).rep c p).holds (.fn (Cases.count acc) code xs,s) t := by
  refine ⟨⟨(fun _ h => by cases h),?_⟩,.fn _ _⟩
  intro vs us fields store valid depth
  obtain ⟨ws⟩ := vs
  have n := (sizes fields).1.trans (reps_length ..)
  have sz : ws.toArray.size = Cases.count acc := n
  rw [← sz]
  refine Realizes.applySaturated (xs := ws.toArray) (by rwa [sz]) ?_
  intro i
  exact next _ us fields store valid (i+1)

-- Each write advances the destination and source by one. The gap between
-- them stays nonempty, even if the two ranges overlap.
theorem slide (xs : Array Value) (gap ys : List Value) (ne : gap ≠ []) :
    (moveSlots (xs ++ gap.toArray ++ ys.toArray)
      (moves xs.size (xs.size + gap.length) ys.length).toArray).shrink (xs.size + ys.length) =
      xs ++ ys.toArray := by
  induction ys generalizing xs gap with
  | nil =>
    apply Array.toList_inj.mp
    simp only [moveSlots,moves,List.length_nil,Nat.add_zero,← Array.forIn_toList,
      List.forIn_nil,pure_bind,Id.run_pure,Array.toList_shrink,Array.toList_append]
    rw [← Array.length_toList (xs := xs), List.append_nil, List.append_nil,List.take_left]
  | cons y ys ih =>
    cases gap with
    | nil => contradiction
    | cons h gap =>
      let arr := xs ++ (h::gap).toArray ++ (y::ys).toArray
      have hd : arr[xs.size+(h::gap).length]! = y := by
        unfold arr
        rw [getElem!_def,Array.getElem?_append_right (by simp)]
        simp
      have shift : arr.set! xs.size y = xs.push y ++ (gap ++ [y]).toArray ++ ys.toArray := by
        apply Array.toList_inj.mp
        simp only [arr,Array.toList_set!,Array.toList_append,Array.toList_push,List.append_assoc]
        rw [List.set_append_right _ _ (by simp)]
        simp
      have step := ih (xs.push y) (gap ++ [y]) (by simp)
      rw [Array.size_push,List.length_append,List.length_singleton,
        show xs.size+1+(gap.length+1) = xs.size+(h::gap).length+1 by simp; omega,
        show xs.size+1+ys.length = xs.size+(y::ys).length by simp; omega] at step
      conv => rhs; rw [List.toArray_cons,← Array.append_assoc]
      simp only [moveSlots,← Array.forIn_toList,List.length_cons,moves,
        List.forIn_cons,pure_bind] at step ⊢
      simp only [List.length_cons] at hd
      rw [hd,shift]
      exact step

theorem call {x : List Value} {child : Value} {pre : Array Value}
    (arity : pre.size + 1 = k.index) (size : x.length = Cases.count acc)
    (len : xs.size = Γ.length) (link : Link p id Γ (Cases.count acc) code)
    (next : Ready c p acc out (xs.push child) code t) :
    Ready c p acc out (((xs.push v) ++ x.toArray) ++ pre.push child) (jump k Γ id (Cases.count acc)) t := by
  intro ws us input u valid depth
  cases depth with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    refine jumpAt (ys := xs.push child ++ ws.toArray) link.bound link.op link.arity ?_ ?_
    · have eq := slide xs (v::x ++ pre.toList) (child::ws) (by simp)
      have n := (sizes input).1.trans (reps_length ..)
      have gap : ((v::x) ++ pre.toList).toArray = #[v] ++ x.toArray ++ pre := by
        apply Array.toList_inj.mp; simp
      rw [List.toArray_cons child ws,gap] at eq
      simp only [List.length_cons,List.length_append,Array.length_toList,size,n,Array.append_assoc] at eq
      rw [← len,← arity]
      simp only [Array.push_eq_append,Array.append_assoc]
      rw [show xs.size+1+Cases.count acc = xs.size+(Cases.count acc+1) by omega,
        show xs.size+Cases.count acc+(pre.size+1) = xs.size+(Cases.count acc+1+pre.size) by omega]
      exact eq
    exact next _ _ input _ (by rwa [countCall_constants,countCall_memo]) d

def same (c : Refinement.Context) (v : Value) : ValueRep c where
  holds result _ := result.1 = v
  expand _ _ _ _ h := h

theorem dispatchMethod {result : MethodResult} {ind names alts} (view : HasFields p) (index : xs[Γ.length]! = v)
    (concrete : ∀ i, v ≠ .thunk i) (valid : Produced p s.constants s.memo)
    (arm : ∀ i w, Produced p w.constants w.memo →
      Selected env p ind names alts result i xs v w t) :
    Realizes (Remember p (result.rep (contextAt env p) p)) s
      (eval p d xs (.cases ind (.var Γ.length) names alts)) t := by
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    rw [← show result.slot.rep (contextAt env p) p = result.rep (contextAt env p) p by cases result <;> rfl]
    refine dispatchVia (out := result) (R := same (contextAt env p) v) (u := .stuck) view s ?_ ?_
    · cases d with
      | zero => rw [demand_step]; exact fun live => False.elim (live rfl)
      | succ d =>
        rw [demand_step]
        simp only [pure_bind,index]
        cases v <;> first | exact fun _ => ⟨rfl,valid⟩ | exact False.elim (concrete _ rfl)
    · intro x w eq prev
      change x = v at eq
      subst x
      exact arm _ _ prev

theorem dispatchSlot {ind names alts} (view : HasFields p) (index : xs[Γ.length]! = v)
    (concrete : ∀ i, v ≠ .thunk i) (valid : Produced p s.constants s.memo)
    (arm : ∀ i w, Produced p w.constants w.memo →
      Selected env p ind names alts (.data out) i xs v w t) :
    Realizes (Remember p (out.rep (contextAt env p))) s
      (eval p d xs (.cases ind (.var Γ.length) names alts)) t :=
  dispatchMethod (result := .data out) view index concrete valid arm

end Lean.Kernel.VM.Core.Accumulator
