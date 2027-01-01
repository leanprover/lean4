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
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.ArrayValue
import all Lean.Kernel.VM.Refinement.ArrayGet
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.ArrayOps
import all Lean.Kernel.VM.ArrayOpsProofs

import all Lean.Kernel.VM.Refinement.Buffer
import all Lean.Kernel.VM.Refinement.Unsigned
import all Lean.Kernel.VM.Refinement.Wrapper
import all Lean.Kernel.VM.Refinement.Word
import all Lean.Kernel.VM.Refinement.ArrayScalar
import all Lean.Kernel.VM.Refinement.ArrayAccess
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

import all Lean.Kernel.VM.Refinement.BufferCode

import all Lean.Kernel.VM.Refinement.BufferData
import all Lean.Kernel.VM.Refinement.BufferSize
import all Lean.Kernel.VM.Refinement.ArrayExtract
import all Lean.Kernel.VM.Refinement.Literal

import all Lean.Kernel.VM.Refinement.BufferPack
import all Lean.Kernel.VM.Refinement.ArrayRead

import all Lean.Kernel.VM.Refinement.BufferEdit
import all Lean.Kernel.VM.Refinement.Decision

import all Lean.Kernel.VM.Refinement.BufferAccess
import all Lean.Kernel.VM.Refinement.BufferGet
import all Lean.Kernel.VM.Refinement.ArrayDefault

import all Lean.Kernel.VM.Refinement.BufferBang

/-! Byte access through the checked and defaulting VM primitives. -/

namespace Lean.Kernel.VM.Refinement.Bytes
open Lean Derive
open Soundness (Closed slots slots_closed fill fill_closed run_ok)

variable {c : Context} {p : Program} {s : Store} {id : Nat} {b : ByteArray}
  {Γ : List Slot} {a i z h : Expr} {x y w : Code}

theorem checked (ok : checkGet c) (link : GeneralLink p id ``ByteArray.get 3)
    (base : NatCode c p Γ x a .bytes) (idx : NatCode c p Γ y i .nat) :
    NatCode c p Γ (.call id #[x,y,.erased])
      (.app (.app (.app (.const ``ByteArray.get []) a) i) h) byte := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  apply Realizes.strictCall link
  refine Arguments.scalar (base.ready limit slots) valid .empty ?_
  intro v _ valid strict hv
  refine Arguments.scalar (idx.ready limit slots) valid strict ?_
  intro j _ valid strict hj
  refine Arguments.erased c valid strict ?_
  intro store valid strict
  refine .nil ⟨rfl,strict,valid,?_⟩
  intro f hf
  change (rep c).holds (f.run #[v,j,.erased],store) _
  rcases hv with ⟨bs,eq,sz,view,ret,shape⟩|⟨why,eq⟩
  · change v = .bytes bs at eq
    subst v
    rcases hj with ⟨n,eq,bound,hn⟩|⟨why,eq⟩
    · change j = .nat n at eq
      subst j
      have eq : f.run #[.bytes bs,.nat n,.erased] =
          (if h : n < bs.size then Value.nat bs[n].toNat else .stuck ``ByteArray.get) := by
        apply ArrayEdit.linked hf
        rw [show builtin? ``ByteArray.get = bytePrim? ``ByteArray.get from rfl]
        simp [bytePrim?,prim,Prim.run]
      rw [eq]
      split
      · rename_i hn'
        exact get ok limit (ρ.read_closed a) (ρ.read_closed i) (ρ.read_closed h) ret shape hn hn'
      · exact .inr ⟨_,rfl⟩
    · change j = .stuck why at eq
      subst j
      exact .inr ⟨_,ArrayEdit.linked hf rfl⟩
  · change v = .stuck why at eq
    subst v
    exact .inr ⟨_,ArrayEdit.linked hf rfl⟩

theorem indexed {coll idx elem valid : Expr} {u₁ u₂ u₃ : Level}
    (ok : checkGet c) (inst : checkGetter c) (link : GeneralLink p id ``ByteArray.get 3)
    (base : NatCode c p Γ x a .bytes) (index : NatCode c p Γ y i .nat) :
    NatCode c p Γ (.call id #[x,y,.erased])
      (.app (.app (.app (.app (.app (.app (.app (.app (.const ``GetElem.getElem [u₁,u₂,u₃]) coll)
        idx) elem) valid) (.const ``ByteArray.instGetElemNatUInt8LtSize [])) a) i) h) byte := by
  refine .expand ?_ (checked (h := h) ok link base index)
  intro ρ v hv
  exact dispatch inst (ρ.read_closed a) (ρ.read_closed i) hv

theorem bangCode (ok : checkBang c) (link : GeneralLink p id ``ByteArray.get! 2)
    (base : NatCode c p Γ x a .bytes) (index : NatCode c p Γ y i .nat) :
    NatCode c p Γ (.call id #[x,y]) (.app (.app (.const ``ByteArray.get! []) a) i) byte := by
  refine NatCode.strictTwo link base index ?_
  intro t u limit ct cu v w store f hv hw hf
  rcases hv with ⟨bs,eq,sz,view,ret,shape⟩|⟨why,eq⟩
  · change v = .bytes bs at eq
    subst v
    rcases hw with ⟨n,eq,small,hn⟩|⟨why,eq⟩
    · change w = .nat n at eq
      subst w
      have eq : f.run #[.bytes bs,.nat n] = Value.nat (read bs n) := by
        apply ArrayEdit.linked hf
        rw [show builtin? ``ByteArray.get! = bytePrim? ``ByteArray.get! from rfl]
        simp [bytePrim?,prim,Prim.run,read]
        split <;> rfl
      rw [eq]
      exact getBang ok limit ct cu ret shape sz hn small
    · change w = .stuck why at eq
      subst w
      exact .inr ⟨_,ArrayEdit.linked hf rfl⟩
  · change v = .stuck why at eq
    subst v
    exact .inr ⟨_,ArrayEdit.linked hf rfl⟩

end Lean.Kernel.VM.Refinement.Bytes
