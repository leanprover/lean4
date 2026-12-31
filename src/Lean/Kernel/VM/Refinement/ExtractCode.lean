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
import all Lean.Kernel.VM.Refinement.ArrayGet
import all Lean.Kernel.VM.Refinement.ArrayCode
import all Lean.Kernel.VM.Refinement.ArrayExtract
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.ArrayOps
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

/-! Prove the reduction rules for the extraction primitive on arrays of materialized values. -/

namespace Lean.Kernel.VM.Refinement
open Lean
open Soundness (Closed)

variable {c : Context} {p : Program} {s : Store} {id d : Nat} {ty : ScalarType}
  {a t b z : Spec.Term} {env : Array Value} {x y w : Code}

theorem Slice.evalExtract (link : GeneralLink p id ``Array.extract 4)
    (ok : check c ``Array.extract) (limit : EnoughBytes c)
    (ca : Closed a) (ct : Closed t) (cb : Closed b) (cz : Closed z)
    (base : Ready c p env x (.array ty) t) (start : Ready c p env y .nat b)
    (stop : Ready c p env w .nat z) (valid : Produced p s.constants s.memo) :
    Realizes (Remember p ((ScalarType.array ty).rep c)) s
      (eval p (d+1) env (.call id #[.erased,x,y,w])) (apps (.const ``Array.extract 1) [a,t,b,z]) := by
  apply Realizes.strictCall link
  refine Arguments.erased c valid .empty ?_
  intro _ valid strict
  refine Arguments.scalar base valid strict ?_
  intro v _ valid strict hv
  refine Arguments.scalar start valid strict ?_
  intro i _ valid strict hi
  refine Arguments.scalar stop valid strict ?_
  intro j u valid strict hj
  refine .nil ⟨rfl, strict, valid, ?_⟩
  intro f hf
  rcases hv with ⟨xs, eq, bound, array⟩ | ⟨reason, eq⟩
  · change v = .array xs at eq
    subst v
    rcases hi with ⟨n, eq, small, hn⟩ | ⟨reason, eq⟩
    · change i = .nat n at eq
      subst i
      rcases hj with ⟨k, eq, _, hk⟩ | ⟨reason, eq⟩
      · change j = .nat k at eq
        subst j
        have eq : f.run #[.erased,.array xs,.nat n,.nat k] = .array (xs.extract n k) :=
          ArrayEdit.linked hf rfl
        exact .inl ⟨xs.extract n k, eq, by rw [Array.size_extract]; omega,
          extract ok (.scalar ty) ca ct cb cz (arrayIndependent ty.independent array u)
            bound limit small hn hk⟩
      · change j = .stuck reason at eq
        subst j
        exact .inr ⟨``Array.extract, ArrayEdit.linked hf rfl⟩
    · change i = .stuck reason at eq
      subst i
      exact .inr ⟨``Array.extract, ArrayEdit.linked hf rfl⟩
  · change v = .stuck reason at eq
    subst v
    exact .inr ⟨``Array.extract, ArrayEdit.linked hf rfl⟩

theorem NatCode.extract {Γ : List Slot} {a t b z : Expr} {u : Level}
    (link : GeneralLink p id ``Array.extract 4) (ok : Slice.check c ``Array.extract)
    (base : NatCode c p Γ x t (.array ty)) (start : NatCode c p Γ y b .nat)
    (stop : NatCode c p Γ w z .nat) :
    NatCode c p Γ (.call id #[.erased,x,y,w])
      (.app (.app (.app (.app (.const ``Array.extract [u]) a) t) b) z) (.array ty) := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  exact Slice.evalExtract link ok limit (ρ.read_closed a) (ρ.read_closed t)
    (ρ.read_closed b) (ρ.read_closed z) (base.ready limit slots) (start.ready limit slots)
    (stop.ready limit slots) valid

theorem NatCode.empty {Γ : List Slot} {name : Name} {a : Expr} {u : Level}
    (link : GeneralLink p id name 1) (which : name = ``Array.empty ∨ name = ``Array.mkArray0)
    (ok : Slice.checkEmpty c (.app (.const name 1) (.hole 0))) :
    NatCode c p Γ (.call id #[.erased]) (.app (.const name [u]) a) (.array ty) := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  apply Realizes.strictCall link
  refine Arguments.erased c valid .empty ?_
  intro _ valid strict
  refine .nil ⟨rfl, strict, valid, ?_⟩
  intro f hf
  have eq : f.run #[.erased] = .array #[] := by
    rcases which with rfl|rfl <;> exact ArrayEdit.linked hf rfl
  exact .inl ⟨#[],eq, Nat.zero_le _, Slice.empty_ok ok (σ := fun _ => ρ.read a)
    (fun _ => ρ.read_closed a)⟩

theorem NatCode.capacity {Γ : List Slot} {name : Name} {a b : Expr} {u : Level}
    (link : GeneralLink p id name 2) (which : name = ``Array.emptyWithCapacity ∨ name = ``Array.mkEmpty)
    (ok : Slice.checkEmpty c (ArrayOps.head name)) :
    NatCode c p Γ (.call id #[.erased,.erased])
      (.app (.app (.const name [u]) a) b) (.array ty) := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  apply Realizes.strictCall link
  refine Arguments.erased c valid .empty ?_
  intro _ valid strict
  refine Arguments.erased c valid strict ?_
  intro _ valid strict
  refine .nil ⟨rfl, strict, valid, ?_⟩
  intro f hf
  have eq : f.run #[.erased,.erased] = .array #[] := by
    rcases which with rfl|rfl <;> exact ArrayEdit.linked hf rfl
  have ca := ρ.read_closed a
  exact .inl ⟨#[],eq,Nat.zero_le _,Slice.empty_ok ok
    (ArrayOps.slots_default ca ca ca (ρ.read_closed b))⟩

end Lean.Kernel.VM.Refinement
