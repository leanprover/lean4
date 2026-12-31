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
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.ArrayValue
import all Lean.Kernel.VM.Refinement.ArrayEdit
import all Lean.Kernel.VM.Refinement.ArrayGet
import all Lean.Kernel.VM.Refinement.ArrayDefault
import all Lean.Kernel.VM.Refinement.ArrayRead
import all Lean.Kernel.VM.Refinement.ArrayScalar
import all Lean.Kernel.VM.Refinement.Vector
import all Lean.Kernel.VM.Refinement.Wrapper
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.ArrayOps
import all Lean.Kernel.VM.ArrayOpsProofs
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.Symbolic

/-!
For total updates, the bounds check selects either the same list operation
as `Array.set` or the unmodified input. The vector operation wraps this update.
-/

namespace Lean.Kernel.VM.Refinement.Update
open Lean Derive
open Soundness (Closed slots slots_closed fill fill_closed run_ok holds)
open ArrayGet (AtHead)

def source (n : Name) : Pattern := .app (.app (ArrayOps.head n) (.hole 2)) (.hole 3)

def test (fits : Bool) : Case :=
  [⟨.op ``Nat.ble [.app (.const ``Nat.succ 0) (.hole 2),ArrayDefault.size],
    if fits then ``Bool.true else ``Bool.false,[]⟩]

def check (c : Context) (name : Name) : Bool :=
  ArrayOps.check c.model .set && ArrayOps.toList c.model && ArrayEdit.checkSize c &&
  decide (Derive.run c.env c.limit (test true) (source name) =
    some (.ctor ``Array.mk [ArrayEdit.field .set])) &&
  decide (Derive.run c.env c.limit (test false) (source name) = some (.call 4 []))

def vector (n : Name) : Pattern :=
  .app (.app (.app (.app (.app (.const n 1) (.hole 0)) (.hole 1)) (.hole 4)) (.hole 2)) (.hole 3)

def mkVectorHead (m : Name) (obj : Pattern) : Pattern :=
  .app (.app (.app (.app (.const m 1) (.hole 0)) obj) (.hole 2)) (.hole 3)

def checkVector (c : Context) (n : Name) : Bool :=
  Wrapper.check c [Vec.layer] Vec.view &&
    match Derive.run c.env c.limit [] (vector n) with
    | some (.ctor ``Vector.mk (.app (.app (.app (.app (.const m 1) (.hole 0)) obj)
        (.hole 2)) (.hole 3) :: rest)) =>
      decide (obj = Vec.view) && check c m &&
        Wrapper.validFields Vec.layer (mkVectorHead m obj) rest
    | _ => false


variable {c : Context} {P : ValueRep c} {s : Store} {xs : Array Value}
  {a t b z k : Spec.Term} {i : Nat} {n : Name} {x : Value}

theorem set (ok : check c n) (ca : Closed a) (ct : Closed t) (cb : Closed b) (cz : Closed z)
    (base : (ArrayRep P).holds (.array xs,s) t)
    (index : Returns c b [] (.nat i)) (item : P.holds (x,s) z)
    (small : Spec.numBytes xs.size ≤ c.limit) (succ : Spec.numBytes (i+1) ≤ c.limit) :
    (ArrayRep P).holds (.array (xs.setIfInBounds i x),s) (apps (.const n 1) [a,t,b,z]) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨set,proj⟩,size⟩,yes⟩,no⟩ := ok
  let σ := slots a a b z t
  have cl : ∀ i, Closed (σ i) := ArrayOps.slots_default ca cb cz ct
  have condition : holds c.model σ (test (decide (i < xs.size))) := by
    have result := ArrayDefault.bounds (z := z) ca ct size base index small succ
    intro w hw
    simp only [test, List.mem_singleton] at hw
    subst w
    exact result _ (List.mem_singleton_self _)
  by_cases bound : i < xs.size
  · rw [decide_eq_true bound] at condition
    exact ⟨[fill σ (ArrayEdit.field .set)], .of_gives
      (run_ok cl condition yes ⟨0,fun _ _ => rfl⟩), _,_,rfl,rfl,
      fill_closed cl (p := ArrayEdit.field .set) rfl,
      ArrayEdit.setField set proj ca ct cb cz base index bound item⟩
  · rw [decide_eq_false bound] at condition
    rw [Array.setIfInBounds_eq_of_size_le (Nat.le_of_not_gt bound)]
    exact AtHead.array (fun _ hw => run_ok cl condition no hw) base

def write (n : Name) (v i x : Value) : Value :=
  match v,i with
  | .array xs, .nat i => .array (xs.setIfInBounds i x)
  | _, _ => .stuck n

variable {v j : Value} {ty : ScalarType}

theorem scalar (name : Name) (ok : check c n) (limit : EnoughBytes c)
    (ca : Closed a) (ct : Closed t) (cb : Closed b) (cz : Closed z)
    (base : (StoredArrayRep (ty.rep c)).holds (v,s) t)
    (index : (NatRep c).holds (j,s) b) (item : (ty.rep c).holds (x,s) z) :
    (StoredArrayRep (ty.rep c)).holds (write name v j x,s) (apps (.const n 1) [a,t,b,z]) := by
  rcases base with ⟨xs, eq, bound, array⟩ | ⟨why,eq⟩
  · change v = .array xs at eq
    subst v
    rcases index with ⟨i, eq, small, hi⟩ | ⟨why,eq⟩
    · change j = .nat i at eq
      subst j
      exact .inl ⟨xs.setIfInBounds i x,rfl,by simpa using bound,
        set ok ca ct cb cz array hi item (ArrayEdit.bytes limit bound) (ArrayDefault.succBytes limit small)⟩
    · change j = .stuck why at eq
      subst j
      exact .inr ⟨name,rfl⟩
  · change v = .stuck why at eq
    subst v
    exact .inr ⟨name,rfl⟩

theorem vectorScalar (ok : checkVector c n) (limit : EnoughBytes c)
    (ca : Closed a) (ck : Closed k) (ct : Closed t) (cb : Closed b) (cz : Closed z)
    (base : ((Vec.rep ty).rep c).holds (v,s) t)
    (index : (NatRep c).holds (j,s) b) (item : (ty.rep c).holds (x,s) z) :
    ((Vec.rep ty).rep c).holds (write n v j x,s) (apps (.const n 1) [a,k,t,b,z]) := by
  by_cases dead : ∃ e, v = .stuck e
  · obtain ⟨e,rfl⟩ := dead
    exact .inr ⟨n,rfl⟩
  simp only [checkVector, Bool.and_eq_true] at ok
  obtain ⟨view,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i m obj rest h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨rfl,ok⟩,fields⟩ := ok
  let σ := slots a k b z t
  have cl : ∀ i, Closed (σ i) := slots_closed ca ck cb cz ct (fun _ _ => rfl) (fun _ _ => rfl)
  have arr := Wrapper.check_sound (P := (ScalarType.array ty).rep c) view cl base
    (fun e he => dead ⟨e,he⟩) (fun _ _ red hu => AtHead.scalar _ (fun _ hw =>
      (red _ (.of_gives hw)).gives) hu)
  exact .inl ⟨_, rest.map (fill σ), .of_gives
    (run_ok (ctx := c.model) (c := []) cl (by simp [holds]) h ⟨0,fun _ _ => rfl⟩),
    Wrapper.fields cl fields, scalar n ok limit ca (fill_closed cl (p := Vec.view) rfl) cb cz arr index item⟩



def checkVectorSet (c : Context) : Bool :=
  Wrapper.check c [Vec.layer] Vec.view && ArrayEdit.check c ``Array.set .set &&
    match Derive.run c.env c.limit [] (.app (vector ``Vector.set) (.hole 5)) with
    | some (.ctor ``Vector.mk (.app (.app (.app (.app (.app (.const ``Array.set 1)
        (.hole 0)) obj) (.hole 2)) (.hole 3)) h :: rest)) =>
      decide (obj = Vec.view) && h.bounded 0 &&
        Wrapper.validFields Vec.layer (.app (mkVectorHead ``Array.set obj) h) rest
    | _ => false

def writeChecked (v i x : Value) : Value :=
  match v,i with
  | .array xs, .nat i =>
    if i < xs.size then .array (xs.setIfInBounds i x) else .stuck ``Vector.set
  | _, _ => .stuck ``Vector.set

theorem vectorSet {h : Spec.Term} (ok : checkVectorSet c)
    (ca : Closed a) (ck : Closed k) (ct : Closed t) (cb : Closed b) (cz : Closed z) (ch : Closed h)
    (base : ((Vec.rep ty).rep c).holds (v,s) t)
    (index : (NatRep c).holds (j,s) b) (item : (ty.rep c).holds (x,s) z) :
    ((Vec.rep ty).rep c).holds (writeChecked v j x,s)
      (apps (.const ``Vector.set 1) [a,k,t,b,z,h]) := by
  by_cases dead : ∃ e, v = .stuck e
  · obtain ⟨e,rfl⟩ := dead
    exact .inr ⟨_,rfl⟩
  simp only [checkVectorSet, Bool.and_eq_true] at ok
  obtain ⟨⟨view,set⟩,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i obj pf rest head
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨rfl,bd⟩,fields⟩ := ok
  let σ := slots a k b z t h
  have cl : ∀ i, Closed (σ i) := slots_closed ca ck cb cz ct ch (fun _ _ => rfl)
  have arr := Wrapper.check_sound (P := (ScalarType.array ty).rep c) view cl base
    (fun e he => dead ⟨e,he⟩) (fun _ _ red hu => AtHead.scalar _ (fun _ hw =>
      (red _ (.of_gives hw)).gives) hu)
  obtain ⟨xs, eq, bound, arr⟩ | why := arr
  case inr => exact False.elim (dead why)
  change v = .array xs at eq
  subst v
  obtain ⟨i, eq, _, idx⟩ | ⟨why,eq⟩ := index
  case inr =>
    change j = .stuck why at eq
    subst j
    exact .inr ⟨_,rfl⟩
  change j = .nat i at eq
  subst j
  rw [writeChecked]
  split
  · rename_i fits
    exact .inl ⟨_, rest.map (fill σ), .of_gives
      (run_ok (ctx := c.model) (c := []) cl (by simp [holds]) head ⟨0,fun _ _ => rfl⟩),
      Wrapper.fields cl fields, .inl ⟨_,rfl,by simpa using bound,
        ArrayEdit.set set ca (fill_closed cl (p := Vec.view) rfl) cb cz
          (fill_closed cl bd) arr idx fits item⟩⟩
  · exact .inr ⟨_,rfl⟩

end Lean.Kernel.VM.Refinement.Update
