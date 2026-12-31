/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Kernel.VM.Basic
import all Init.ShareCommon

/-! Exact equality for memoized constructor arguments. -/

namespace Lean.Kernel.VM.Memo
open Lean

@[always_inline] def arraysAt (xs ys : @& Array α)
    (test : ∀ i (h : i < xs.size) (k : i < ys.size), Decidable (xs[i] = ys[i])) :
    Decidable (xs = ys) :=
  if h : xs.size = ys.size then
    let pred := fun i : Fin xs.size => xs[i.val] = ys[i.val]
    letI : DecidablePred pred := fun i => test i.val i.isLt (h ▸ i.isLt)
    decidable_of_iff (∀ i, pred i) ⟨fun e => Array.ext h fun i hi _ => e ⟨i, hi⟩,
      by intro he; subst ys; exact fun _ => rfl⟩
  else isFalse fun e => h (e ▸ rfl)

@[always_inline] def arrays (xs ys : @& Array α)
    (test : ∀ a ∈ xs, ∀ b : α, Decidable (a = b)) : Decidable (xs = ys) :=
  arraysAt xs ys fun i _ _ => test xs[i] (by simp) ys[i]

instance litDec : DecidableEq Literal := by
  intro x y
  cases x <;> cases y <;> simp <;> infer_instance

set_option maxHeartbeats 1500000 in
def codeEq (x y : Code) : Decidable (x = y) := by
  cases x <;> cases y <;> simp <;> try exact inferInstance
  all_goals repeat' first
    | exact inferInstance
    | refine @instDecidableAnd _ _ ?_ ?_
    | exact withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) _ _ (fun _ => codeEq _ _)
    | exact arrays _ _ (fun x _ y =>
        withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) x y (fun _ => codeEq x y))
termination_by sizeOf x
decreasing_by
  all_goals
    simp_wf <;>
    first | omega | (rename_i h; have := Array.sizeOf_lt_of_mem h; omega)

-- Different closures can contain equal decision trees with shared alternatives.
-- Share the alternatives across the two trees before comparing them.
def sharedCode (x y : Code) : Decidable (x = y) :=
  let pair := ShareCommon.shareCommon (x, y)
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) pair.1 pair.2 fun _ => codeEq pair.1 pair.2

public def sameCode (x y : @& Code) : Bool :=
  letI : Decidable (x = y) := sharedCode x y
  withPtrEq x y (fun _ => decide (x = y)) (fun h => decide_eq_true h)

public theorem sameCode_eq (x y : Code) : sameCode x y = true ↔ x = y := by
  letI : Decidable (x = y) := sharedCode x y
  exact decide_eq_true_iff

set_option maxHeartbeats 1500000 in
def valueEq (x y : Value) : Decidable (x = y) := by
  cases x <;> cases y <;> simp <;> try exact inferInstance
  all_goals repeat' first
    | exact inferInstance
    | refine @instDecidableAnd _ _ ?_ ?_
    | exact withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) _ _ (fun _ => codeEq _ _)
    | exact valueEq _ _
    | exact arrays _ _ (fun x _ y =>
        withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) x y (fun _ => valueEq x y))
termination_by sizeOf x
decreasing_by
  all_goals
    simp_wf <;>
    first | omega | (rename_i h; have := Array.sizeOf_lt_of_mem h; omega)

-- Compare the small prefix that usually separates two arguments. For larger
-- subtrees, share equal nodes across the pair before comparing. Otherwise
-- independently allocated copies of a DAG can take exponential time.
def sharedEq (x y : Value) : Decidable (x = y) :=
  let pair := ShareCommon.shareCommon (x, y)
  valueEq pair.1 pair.2

def fastEq (depth budget : Nat) (x y : @& Value) : Decidable (x = y) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) x y fun _ =>
    match depth, x, y with
    | d+1, .ctor n i a, .ctor m j b =>
      if a.size > budget then
        sharedEq (.ctor n i a) (.ctor m j b)
      else
        letI := arrays a b fun x _ y => fastEq d (budget / a.size) x y
        decidable_of_iff (n = m ∧ i = j ∧ a = b) (by simp)
    | d+1, .fn i c a, .fn j e b =>
      if a.size > budget then
        sharedEq (.fn i c a) (.fn j e b)
      else
        -- A scalar capture cannot recurse. Divide the remaining search
        -- among the slots that can lead to another frame.
        let live := a.countP fun
          | .nat .. | .int .. | .erased => false
          | _ => true
        letI := arrays a b fun x _ y => fastEq d (budget / live) x y
        letI := decidable_of_iff (sameCode c e) (sameCode_eq c e)
        decidable_of_iff (i = j ∧ c = e ∧ a = b) (by simp)
    | _, .nat i, .nat j => decidable_of_iff (i = j) (by simp)
    | _, .int i, .int j => decidable_of_iff (i = j) (by simp)
    | _, x, y => sharedEq x y

-- Share compound rows across the whole comparison, once. Scalar arrays
-- and repeated references to the very same row never force the copy.
def elementsEq (xs ys : @& Array Value) : Decidable (xs = ys) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) xs ys fun _ =>
    let shared := Thunk.mk fun _ => ShareCommon.shareCommon (xs, ys)
    arraysAt xs ys fun i h k =>
      if xs[i] matches .nat .. | .int .. | .erased then valueEq xs[i] ys[i] else
      withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) xs[i] ys[i] fun _ =>
        let pair := shared.get
        let a := pair.1[i]'h
        let b := pair.2[i]'k
        withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ => valueEq a b

-- Compare the list spine separately to avoid halving the budget for
-- every constructor in a linear chain.
def spineEq (depth : Nat) (x y : @& Value) : Decidable (x = y) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) x y fun _ =>
    match depth, x, y with
    | d+1, .ctor ``List.cons i #[a,as], .ctor ``List.cons j #[b,bs] =>
      letI := fastEq 12 64 a b
      letI := spineEq d as bs
      decidable_of_iff (i = j ∧ a = b ∧ as = bs) (by simp)
    | d+1, .chunk a i as, .chunk b j bs =>
      letI := elementsEq a b
      letI := spineEq d as bs
      decidable_of_iff (a = b ∧ i = j ∧ as = bs) (by simp)
    | _, .array a, .array b =>
      letI := elementsEq a b
      decidable_of_iff (a = b) (by simp)
    | _, x, y => fastEq 12 64 x y

public def sameValue (x y : @& Value) : Bool :=
  letI := spineEq 64 x y
  decide (x = y)

public theorem sameValue_eq (x y : Value) : sameValue x y = true ↔ x = y := by
  letI := spineEq 64 x y
  exact decide_eq_true_iff

end Lean.Kernel.VM.Memo
