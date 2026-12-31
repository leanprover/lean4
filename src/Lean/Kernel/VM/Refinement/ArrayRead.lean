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
import all Lean.Kernel.VM.Refinement.ArrayAccess
import all Lean.Kernel.VM.Refinement.ArrayDefault
import all Lean.Kernel.VM.Refinement.ArrayScalar
import all Lean.Kernel.VM.Refinement.Inhabited
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Number
import all Lean.Kernel.VM.DeriveProofs

/-! Array access with a materialized default value. -/

namespace Lean.Kernel.VM.Refinement
open Lean
open Soundness (Closed)

variable {c : Context} {p : Program} {s : Store} {id d : Nat} {ty : ScalarType}
  {a t b z : Spec.Term} {env : Array Value} {x y w : Code}

namespace ArrayDefault

-- An index can use all of maxBits. The bounds check also computes its successor.
theorem succBytes {n : Nat} (limit : EnoughBytes c) (ok : Scalar.bounded n) :
    Spec.numBytes (n+1) ≤ c.limit := by
  by_cases hn : n = 0
  · subst n
    exact Nat.le_trans (show Spec.numBytes 1 ≤ Scalar.maxBits * 8 by decide) limit
  have bound : numBytes (n+1) ≤ numBytes n + 8 := Number.numBytes_add (by omega)
  rw [Number.bytes_log2 n] at bound
  have h := log2_bound ok
  change numBytes (n+1) ≤ _
  unfold EnoughBytes Scalar.maxBits at *
  omega

theorem evalGetD (link : GeneralLink p id ``Array.getD 4)
    (ok : check c ``Array.getD) (limit : EnoughBytes c)
    (ca : Closed a) (ct : Closed t) (cb : Closed b) (cz : Closed z)
    (base : Ready c p env x (.array ty) t) (idx : Ready c p env y .nat b)
    (other : Ready c p env w ty z) (valid : Produced p s.constants s.memo) :
    Realizes (Remember p (ty.rep c)) s (eval p (d+1) env (.call id #[.erased,x,y,w]))
      (apps (.const ``Array.getD 1) [a,t,b,z]) := by
  apply Realizes.strictCall link
  refine Arguments.erased c valid .empty ?_
  intro _ valid strict
  refine Arguments.scalar base valid strict ?_
  intro v _ valid strict hv
  refine Arguments.scalar idx valid strict ?_
  intro i _ valid strict hi
  refine Arguments.scalar other valid strict ?_
  intro x u valid strict hx
  refine .nil ⟨rfl, strict, valid, ?_⟩
  intro f hf
  rcases hv with ⟨xs, eq, bound, array⟩ | ⟨reason, eq⟩
  · change v = .array xs at eq
    subst v
    rcases hi with ⟨n, eq, small, hn⟩ | ⟨reason, eq⟩
    · change i = .nat n at eq
      subst i
      exact runGetD hf ok (.scalar ty) ca ct cb cz (arrayIndependent ty.independent array u)
        hn (ArrayEdit.bytes limit bound) (succBytes limit small) (fun _ => hx)
    · change i = .stuck reason at eq
      subst i
      change (ty.rep c).holds (f.run #[.erased,.array xs,.stuck reason,x], u) _
      rw [show f.run #[.erased,.array xs,.stuck reason,x] = .stuck ``Array.getD from ArrayEdit.linked hf rfl]
      exact ty.stuck _ _ _ _
  · change v = .stuck reason at eq
    subst v
    change (ty.rep c).holds (f.run #[.erased,.stuck reason,i,x], u) _
    rw [show f.run #[.erased,.stuck reason,i,x] = .stuck ``Array.getD from ArrayEdit.linked hf rfl]
    exact ty.stuck _ _ _ _

end ArrayDefault

theorem NatCode.getD {Γ : List Slot} {a t b z : Expr} {u : Level}
    (link : GeneralLink p id ``Array.getD 4) (ok : ArrayDefault.check c ``Array.getD)
    (base : NatCode c p Γ x t (.array ty)) (index : NatCode c p Γ y b .nat)
    (other : NatCode c p Γ w z ty) :
    NatCode c p Γ (.call id #[.erased,x,y,w])
      (.app (.app (.app (.app (.const ``Array.getD [u]) a) t) b) z) ty := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  exact ArrayDefault.evalGetD link ok limit (ρ.read_closed a) (ρ.read_closed t)
    (ρ.read_closed b) (ρ.read_closed z) (base.ready limit slots) (index.ready limit slots)
    (other.ready limit slots) valid

theorem ArrayDefault.evalGetBang (link : GeneralLink p id ``Array.get!Internal 4)
    (ok : checkBang c ``Array.get!Internal) (limit : EnoughBytes c)
    (ca : Closed a) (ct : Closed t) (cb : Closed b) (cz : Closed z)
    (base : Ready c p env x (.array ty) t) (idx : Ready c p env y .nat b)
    (inst : Ready c p env w ty.inhabited z) (valid : Produced p s.constants s.memo) :
    Realizes (Remember p (ty.rep c)) s (eval p (d+1) env (.call id #[.erased,w,x,y]))
      (apps (.const ``Array.get!Internal 1) [a,z,t,b]) := by
  apply Realizes.strictCall link
  refine Arguments.erased c valid .empty ?_
  intro _ valid strict
  refine Arguments.scalar inst valid strict ?_
  intro dict _ valid strict hd
  refine Arguments.scalar base valid strict ?_
  intro v _ valid strict hv
  refine Arguments.scalar idx valid strict ?_
  intro i u valid strict hi
  refine .nil ⟨rfl, strict, valid, ?_⟩
  intro f hf
  change (ty.rep c).holds (f.run #[.erased,dict,v,i], u) _
  rcases hv with ⟨xs, eq, bound, array⟩ | ⟨reason, eq⟩
  · change v = .array xs at eq
    subst v
    rcases hi with ⟨n, eq, small, hn⟩ | ⟨reason, eq⟩
    · change i = .nat n at eq
      subst i
      exact runGetBang hf ok (.scalar ty) ca ct cb cz (arrayIndependent ty.independent array u)
        hn (ArrayEdit.bytes limit bound) (succBytes limit small)
        (ScalarType.defaultField hd u) (fun _ _ => ty.stuck _ _ _ _)
    · change i = .stuck reason at eq
      subst i
      rw [show f.run #[.erased,dict,.array xs,.stuck reason] = .stuck ``Array.get!Internal from
        ArrayEdit.linked hf rfl]
      exact ty.stuck _ _ _ _
  · change v = .stuck reason at eq
    subst v
    rw [show f.run #[.erased,dict,.stuck reason,i] = .stuck ``Array.get!Internal from ArrayEdit.linked hf rfl]
    exact ty.stuck _ _ _ _

theorem NatCode.getBang {Γ : List Slot} {a t b z : Expr} {u : Level}
    (link : GeneralLink p id ``Array.get!Internal 4)
    (ok : ArrayDefault.checkBang c ``Array.get!Internal)
    (base : NatCode c p Γ x t (.array ty)) (index : NatCode c p Γ y b .nat)
    (inst : NatCode c p Γ w z ty.inhabited) :
    NatCode c p Γ (.call id #[.erased,w,x,y])
      (.app (.app (.app (.app (.const ``Array.get!Internal [u]) a) z) t) b) ty := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  exact ArrayDefault.evalGetBang link ok limit (ρ.read_closed a) (ρ.read_closed t)
    (ρ.read_closed b) (ρ.read_closed z) (base.ready limit slots) (index.ready limit slots)
    (inst.ready limit slots) valid

theorem NatCode.getElemBang {Γ : List Slot} {a t b z coll idx elem valid : Expr}
    {u u₁ u₂ u₃ : Level} (link : GeneralLink p id ``Array.get!Internal 4)
    (ok : ArrayDefault.checkBang c ``Array.get!Internal)
    (dispatch : ArrayAccess.bang c ``Array.instGetElem?NatLtSize)
    (base : NatCode c p Γ x t (.array ty)) (index : NatCode c p Γ y b .nat)
    (inst : NatCode c p Γ w z ty.inhabited) :
    NatCode c p Γ (.call id #[.erased,w,x,y])
      (.app (.app (.app (.app (.app (.app (.app (.app (.const ``GetElem?.getElem! [u₁,u₂,u₃]) coll)
        idx) elem) valid) (.app (.const ``Array.instGetElem?NatLtSize [u]) a)) z) t) b) ty := by
  refine .expand ?_ (NatCode.getBang (a := a) (u := u) link ok base index inst)
  intro ρ
  exact (ArrayAccess.dispatchBang (coll := ρ.read coll) (idx := ρ.read idx)
    (elem := ρ.read elem) (valid := ρ.read valid) (i := ρ.read b) dispatch
    (ρ.read_closed a) (ρ.read_closed t) (ρ.read_closed z)).observes

end Lean.Kernel.VM.Refinement
