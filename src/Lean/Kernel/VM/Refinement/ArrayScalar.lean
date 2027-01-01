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
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.ArrayValue
import all Lean.Kernel.VM.Refinement.ArrayEdit
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Number
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.ArrayOps

/-!
Preservation of array representations by the VM's strict calls. Each
successful update preserves the size bound or checks it at runtime.
-/

namespace Lean.Kernel.VM.Refinement.ArrayEdit
open Lean
open Soundness (Closed)

variable {c : Context} {p : Program} {s : Store} {id d : Nat} {ty : ScalarType}
  {a t b z h : Spec.Term} {env : Array Value} {x y w : Code}

theorem fits {i : Nat} (small : i ≤ maxItems) : Scalar.bounded i :=
  bounded_of_le (a := maxItems) (by decide) small

theorem bytes {i : Nat} (limit : EnoughBytes c) (small : i ≤ maxItems) :
    numBytes i ≤ c.limit :=
  Nat.le_trans (bytes_le i) (Nat.le_trans (Nat.mul_le_mul_right 8 (log2_bound (fits small))) limit)

theorem size {P : ValueRep c} {xs : Array Value} (ok : checkSize c) (limit : EnoughBytes c)
    (ca : Closed a) (ct : Closed t)
    (base : (ArrayRep P).holds (.array xs,s) t) (small : xs.size ≤ maxItems) :
    Returns c (apps (.const ``Array.size 1) [a,t]) [] (.nat xs.size) := by
  obtain ⟨f,link⟩ : ∃ f, builtin? ``Array.size = some f := ⟨_,rfl⟩
  obtain ⟨n, res, val⟩ := runSize link ok ca ct base (bytes limit small)
  have eq : f.run #[.erased, .array xs] = .nat xs.size := linked link rfl
  cases Value.nat.inj (res.symm.trans eq)
  exact val

theorem evalReplicate (link : GeneralLink p id ``Array.replicate 3)
    (ok : check c ``Array.replicate .replicate) (limit : EnoughBytes c)
    (ca : Closed a) (cb : Closed b) (cz : Closed z)
    (count : Ready c p env x .nat b) (item : Ready c p env y ty z)
    (valid : Produced p s.constants s.memo) :
    Realizes (Remember p ((ScalarType.array ty).rep c)) s
      (eval p (d+1) env (.call id #[.erased,x,y])) (apps (.const ``Array.replicate 1) [a,b,z]) := by
  apply Realizes.strictCall link
  refine Arguments.erased c valid .empty ?_
  intro _ valid strict
  refine Arguments.scalar count valid strict ?_
  intro v _ valid strict hv
  refine Arguments.scalar item valid strict ?_
  intro x u valid strict hx
  refine .nil ⟨rfl, strict, valid, ?_⟩
  intro f hf
  rcases hv with ⟨i, eq, _, hi⟩ | ⟨reason, eq⟩
  · change v = .nat i at eq
    subst v
    have result : f.run #[.erased, .nat i, x] =
        (if i ≤ maxItems then .array (.replicate i x) else .stuck ``Array.replicate) := linked hf rfl
    change (StoredArrayRep (ty.rep c)).holds (f.run #[.erased, .nat i, x], u) _
    rw [result]
    split
    · rename_i small
      exact .inl ⟨_, rfl, by simpa, replicate ok ca cb cz hi (bytes limit small) hx⟩
    · exact .inr ⟨_, rfl⟩
  · change v = .stuck reason at eq
    subst v
    exact .inr ⟨``Array.replicate, linked hf rfl⟩

theorem evalPush (link : GeneralLink p id ``Array.push 3)
    (ok : check c ``Array.push .push)
    (ca : Closed a) (ct : Closed t) (cz : Closed z)
    (base : Ready c p env x (.array ty) t) (item : Ready c p env y ty z)
    (valid : Produced p s.constants s.memo) :
    Realizes (Remember p ((ScalarType.array ty).rep c)) s
      (eval p (d+1) env (.call id #[.erased,x,y])) (apps (.const ``Array.push 1) [a,t,z]) := by
  apply Realizes.strictCall link
  refine Arguments.erased c valid .empty ?_
  intro _ valid strict
  refine Arguments.scalar base valid strict ?_
  intro v _ valid strict hv
  refine Arguments.scalar item valid strict ?_
  intro x u valid strict hx
  refine .nil ⟨rfl, strict, valid, ?_⟩
  intro f hf
  rcases hv with ⟨xs, eq, _, array⟩ | ⟨reason, eq⟩
  · change v = .array xs at eq
    subst v
    have result : f.run #[.erased, .array xs, x] =
        (if xs.size < maxItems then .array (xs.push x) else .stuck ``Array.push) := linked hf rfl
    change (StoredArrayRep (ty.rep c)).holds (f.run #[.erased, .array xs, x], u) _
    rw [result]
    split
    · rename_i small
      exact .inl ⟨_, rfl, by rw [Array.size_push]; exact small, push ok ca ct cz (arrayIndependent ty.independent array u) hx⟩
    · exact .inr ⟨_, rfl⟩
  · change v = .stuck reason at eq
    subst v
    exact .inr ⟨``Array.push, linked hf rfl⟩

theorem evalPop (link : GeneralLink p id ``Array.pop 2) (ok : check c ``Array.pop .pop)
    (ca : Closed a) (ct : Closed t)
    (base : Ready c p env x (.array ty) t) (valid : Produced p s.constants s.memo) :
    Realizes (Remember p ((ScalarType.array ty).rep c)) s
      (eval p (d+1) env (.call id #[.erased,x])) (apps (.const ``Array.pop 1) [a,t]) := by
  apply Realizes.strictCall link
  refine Arguments.erased c valid .empty ?_
  intro _ valid strict
  refine Arguments.scalar base valid strict ?_
  intro v u valid strict hv
  refine .nil ⟨rfl, strict, valid, ?_⟩
  intro f hf
  rcases hv with ⟨xs, eq, bound, array⟩ | ⟨reason, eq⟩
  · change v = .array xs at eq
    subst v
    exact .inl ⟨xs.pop, linked hf rfl, by rw [Array.size_pop]; omega, pop ok ca ct array⟩
  · change v = .stuck reason at eq
    subst v
    exact .inr ⟨``Array.pop, linked hf rfl⟩

theorem evalLength (link : GeneralLink p id ``Array.size 2) (ok : checkSize c)
    (limit : EnoughBytes c) (ca : Closed a) (ct : Closed t)
    (base : Ready c p env x (.array ty) t) (valid : Produced p s.constants s.memo) :
    Realizes (Remember p (NatRep c)) s
      (eval p (d+1) env (.call id #[.erased,x])) (apps (.const ``Array.size 1) [a,t]) := by
  apply Realizes.strictCall (ty := .nat) link
  refine Arguments.erased c valid .empty ?_
  intro _ valid strict
  refine Arguments.scalar base valid strict ?_
  intro v u valid strict hv
  refine .nil ⟨rfl, strict, valid, ?_⟩
  intro f hf
  rcases hv with ⟨xs, eq, bound, array⟩ | ⟨reason, eq⟩
  · change v = .array xs at eq
    subst v
    obtain ⟨n, res, val⟩ := runSize hf ok ca ct array (bytes limit bound)
    have eq : f.run #[.erased, .array xs] = .nat xs.size := linked hf rfl
    cases Value.nat.inj (res.symm.trans eq)
    exact .inl ⟨_, res, fits bound, val⟩
  · change v = .stuck reason at eq
    subst v
    exact .inr ⟨``Array.size, linked hf rfl⟩

theorem evalSet (link : GeneralLink p id ``Array.set 5) (ok : check c ``Array.set .set)
    (ca : Closed a) (ct : Closed t) (cb : Closed b) (cz : Closed z) (ch : Closed h)
    (base : Ready c p env x (.array ty) t) (idx : Ready c p env y .nat b)
    (item : Ready c p env w ty z) (valid : Produced p s.constants s.memo) :
    Realizes (Remember p ((ScalarType.array ty).rep c)) s
      (eval p (d+1) env (.call id #[.erased,x,y,w,.erased]))
      (apps (.const ``Array.set 1) [a,t,b,z,h]) := by
  apply Realizes.strictCall link
  refine Arguments.erased c valid .empty ?_
  intro _ valid strict
  refine Arguments.scalar base valid strict ?_
  intro v _ valid strict hv
  refine Arguments.scalar idx valid strict ?_
  intro i _ valid strict hi
  refine Arguments.scalar item valid strict ?_
  intro x _ valid strict hx
  refine Arguments.erased c valid strict ?_
  intro u valid strict
  refine .nil ⟨rfl, strict, valid, ?_⟩
  intro f hf
  rcases hv with ⟨xs, eq, bound, array⟩ | ⟨reason, eq⟩
  · change v = .array xs at eq
    subst v
    rcases hi with ⟨n, eq, _, hn⟩ | ⟨reason, eq⟩
    · change i = .nat n at eq
      subst i
      change (StoredArrayRep (ty.rep c)).holds (f.run #[.erased, .array xs, .nat n, x, .erased], u) _
      rw [runSet_eq hf]
      split
      · rename_i lt
        exact .inl ⟨_, rfl, by simpa using bound,
          set ok ca ct cb cz ch (arrayIndependent ty.independent array u) hn lt (ScalarType.restate hx u)⟩
      · exact .inr ⟨_, rfl⟩
    · change i = .stuck reason at eq
      subst i
      exact .inr ⟨``Array.set, linked hf rfl⟩
  · change v = .stuck reason at eq
    subst v
    exact .inr ⟨``Array.set, linked hf rfl⟩

end Lean.Kernel.VM.Refinement.ArrayEdit
