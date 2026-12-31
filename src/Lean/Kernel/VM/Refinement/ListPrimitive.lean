/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Refinement.General
import all Lean.Kernel.VM.Refinement.StrictCall
import all Lean.Kernel.VM.Refinement.ArrayEdit
import all Lean.Kernel.VM.Refinement.ArrayCode
import all Lean.Kernel.VM.Refinement.ListValue
import all Lean.Kernel.VM.Refinement.ChunkRead
import all Lean.Kernel.VM.Refinement.ArrayScalar
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.ArrayValue
import all Lean.Kernel.VM.Refinement.ArrayGet
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.ArrayOps
import all Lean.Kernel.VM.ArrayOpsProofs

/-! List length and repetition use the same validated recurrences as the backing list of an array. -/

namespace Lean.Kernel.VM.Refinement
open Lean Derive

variable {c : Context} {p : Program} {s : Store} {id : Nat} {ty : ScalarType}
  {Γ : List Slot} {a t z : Expr} {x y : Code} {u : Level}

theorem listLength_step (v : Value) (n : Nat) :
    listLength v n =
      match v.consView with
      | .ctor _ 0 fields => if fields.isEmpty then .nat n else .stuck ``List.length
      | .ctor _ 1 fields =>
        if h : n < maxItems ∧ fields.size = 2 then
          listLength fields[1] (n+1)
        else .stuck ``List.length
      | _ => .stuck ``List.length := by
  cases v <;> rw [listLength.eq_def] <;> try rfl
  case ctor _ tag _ => obtain _ | ⟨_ | tag⟩ := tag <;> rfl
  case chunk vs i tail =>
    by_cases pos : i < vs.size
    · by_cases eq : i+1 = vs.size
      · simp [Value.consView,pos,eq,show vs.size - i = 1 by omega, Nat.lt_iff_add_one_le]
      · simp [Value.consView,pos,eq]
        rw [listLength.eq_def (.chunk vs (i+1) tail) (n+1)]
        simp only [Bool.and_eq_true,decide_eq_true_eq]
        have sum : n+1 + (vs.size - (i+1)) = n + (vs.size-i) := by omega
        by_cases small : n + (vs.size-i) ≤ maxItems
        · simp [small, sum, show i+1 < vs.size by omega,show n < maxItems by omega]
        · simp [small,sum]
    · simp [Value.consView,pos]

theorem listLength_eq {v : Value} {xs : List Value} {r : Option Value} (layout : Chunk.Layout v xs r)
    (n : Nat) (small : n ≤ maxItems) :
    (listLength v n = .nat (n + xs.length) ∧ n + xs.length ≤ maxItems ∧ r = none) ∨
    listLength v n = .stuck ``List.length := by
  induction layout generalizing n with
  | nil =>
    left
    rw [listLength_step]
    simp [Value.consView,small]
  | blocked => exact .inr (by rw [listLength_step]; rfl)
  | @cons x xs v tail r head _ ih =>
    rw [listLength_step,head]
    by_cases h : n < maxItems
    · simpa [h,show n + (xs.length + 1) = n + 1 + xs.length by omega] using ih (n+1) h
    · exact .inr (by simp [h])

theorem listLength_result {v : Value} {store : Store} {a t : Spec.Term}
    (limit : EnoughBytes c)
    (ok : Loop.detect? c.env c.limit ``List.length 1 = some .length)
    (ca : Soundness.Closed a) (ct : Soundness.Closed t)
    (hv : (ChunkRep (ty.rep c)).holds (v,store) t) :
    ∀ f, builtin? ``List.length = some f →
      (NatRep c).holds (f.run #[.erased,v],store) (.app (.app (.const ``List.length 1) a) t) := by
  intro f hf
  have eq : f.run #[.erased,v] = Lean.Kernel.VM.listLength v := ArrayEdit.linked hf rfl
  change (NatRep c).holds (f.run #[.erased,v],store) _
  rw [eq]
  obtain ⟨vs,r,layout,items⟩ := Chunk.expose hv
  rcases listLength_eq layout 0 (Nat.zero_le _) with ⟨read,small,rfl⟩|stuck
  · rw [read,Nat.zero_add]
    rw [Nat.zero_add] at small
    obtain ⟨_,_,spec,hn,hs,_⟩ := Soundness.detect_ok (ctx := c.model) ok
    have valid := (items store).lengthAux ca ct
      (ArrayEdit.bytes limit small) spec hn hs (by intro _ _; rfl)
    exact .inl ⟨_,rfl,ArrayEdit.fits small,.of_gives valid⟩
  · rw [stuck]
    exact .inr ⟨_,rfl⟩

theorem NatCode.listLength (link : GeneralLink p id ``List.length 2)
    (ok : Loop.detect? c.env c.limit ``List.length 1 = some .length)
    (src : NatCode c p Γ x t (.chunk ty)) : NatCode c p Γ (.call id #[.erased,x])
      (.app (.app (.const ``List.length [u]) a) t) .nat := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  apply Realizes.strictCall link
  refine Arguments.erased c valid .empty ?_
  intro _ valid strict
  refine Arguments.scalar (src.ready limit slots) valid strict ?_
  intro v store valid strict hv
  refine .nil ⟨rfl,strict,valid,?_⟩
  exact listLength_result limit ok (ρ.read_closed a) (ρ.read_closed t) hv

theorem NatCode.listReplicate (link : GeneralLink p id ``List.replicate 3)
    (ok : ArrayOps.check c.model .replicate)
    (count : NatCode c p Γ x t .nat) (item : NatCode c p Γ y z ty) :
    NatCode c p Γ (.call id #[.erased,x,y])
      (.app (.app (.app (.const ``List.replicate [u]) a) t) z) (.list ty) := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  apply Realizes.strictCall link
  refine Arguments.erased c valid .empty ?_
  intro _ valid strict
  refine Arguments.scalar (count.ready limit slots) valid strict ?_
  intro v _ valid strict hv
  refine Arguments.scalar (item.ready limit slots) valid strict ?_
  intro value store valid strict hx
  refine .nil ⟨rfl,strict,valid,?_⟩
  intro f hf
  rcases hv with ⟨n,h,_,index⟩|⟨why,h⟩
  · change v = .nat n at h
    subst v
    have eq : f.run #[.erased,.nat n,value] = (if n ≤ maxItems then
        copies value n (.ctor ``List.nil 0 #[]) else .stuck ``List.replicate) := ArrayEdit.linked hf rfl
    change (ListRep (ty.rep c)).holds (f.run #[.erased,.nat n,value],store) _
    rw [eq,copies_eq]
    split
    · rename_i small
      obtain ⟨p,bd,eq,inv,_⟩ := ArrayOps.checked ok
      refine .inl ⟨List.replicate n value,rfl,fun store' => ?_⟩
      exact ArrayOps.Spine.replicate (R := fun x u => (ty.rep c).holds (x,store') u)
        (ρ.read_closed a) (ρ.read_closed t) (ρ.read_closed z)
        (ScalarType.restate hx store') index.gives (ArrayEdit.bytes limit small)
        bd inv eq (by intro _ _ _ _ _ _ _ _; rfl)
    · exact .inr ⟨_,rfl⟩
  · change v = .stuck why at h
    subst v
    exact .inr ⟨_,ArrayEdit.linked hf rfl⟩

end Lean.Kernel.VM.Refinement
