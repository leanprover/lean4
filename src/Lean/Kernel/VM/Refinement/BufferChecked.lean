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
import all Lean.Kernel.VM.Refinement.ArrayUpdate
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

def checkSetProof (c : Context) : Bool :=
  checkByte c && ArrayEdit.check c ``Array.set .set &&
  decide (Derive.run c.env c.limit [unwrap]
    (.app (.app (.app (.app (.const ``ByteArray.set 0) (.hole 4)) (.hole 2)) (.hole 3)) (.hole 6)) =
    some (.ctor ``ByteArray.mk [.app (.app (.app (.app (.app (.const ``Array.set 1) u8) (.hole 5))
      (.hole 2)) (.hole 3)) (.hole 6)]))

theorem update {t i z h : Spec.Term} {n a : Nat} {v : Spec.Value}
    (ok : checkSetProof c) (limit : EnoughBytes c)
    (ct : Closed t) (ci : Closed i) (cz : Closed z) (ch : Closed h)
    (ret : Returns c t [] v) (shape : Buffer (rep c) b v) (bound : b.size ≤ maxItems)
    (hn : Returns c i [] (.nat n)) (idx : n < b.size)
    (small : a < 256) (item : (rep c).holds (.nat a,s) z) :
    (BytesRep (rep c)).holds (.bytes (write b n a),s) (apps (.const ``ByteArray.set 0) [t,i,z,h]) := by
  simp only [checkSetProof,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨u,cu,view,data⟩ := expose ok.1.1 limit shape
  have cl := slots_closed ct ct ci cz ct cu ch
  let body := apps (.const ``Array.set 1) [.const ``UInt8 0,u,i,z,h]
  have cb : Closed body := by
    intro x j
    simp [body,apps,Spec.subst,cu x j,ci x j,cz x j,ch x j]
  refine .inl ⟨_,rfl,by rw [size_write b n a small]; exact bound,_,.of_gives ?_,.array cb ?_⟩
  · apply run_ok (ctx := c.model) cl _ ok.2 ⟨0,fun _ _ => rfl⟩
    intro w hw
    simp only [List.mem_singleton] at hw
    subst w
    exact ⟨_,ret.gives,view⟩
  · intro store
    rw [unpack_write b n a small]
    exact ArrayEdit.set ok.1.2 (a := .const ``UInt8 0) (fun _ _ => rfl) cu ci cz ch
      (data store) hn (by rw [unpack_size]; exact idx) (ScalarType.restate (ty := byte) item store)

theorem setProof (ok : checkSetProof c) (link : GeneralLink p id ``ByteArray.set 4)
    (base : NatCode c p Γ x a .bytes) (idx : NatCode c p Γ y i .nat)
    (item : NatCode c p Γ w z byte) :
    NatCode c p Γ (.call id #[x,y,w,.erased])
      (.app (.app (.app (.app (.const ``ByteArray.set []) a) i) z) h) .bytes := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  apply Realizes.strictCall link
  refine Arguments.scalar (base.ready limit slots) valid .empty ?_
  intro v _ valid strict hv
  refine Arguments.scalar (idx.ready limit slots) valid strict ?_
  intro j _ valid strict hj
  refine Arguments.scalar (item.ready limit slots) valid strict ?_
  intro m _ valid strict hm
  refine Arguments.erased c valid strict ?_
  intro store valid strict
  refine .nil ⟨rfl,strict,valid,?_⟩
  intro f hf
  change (BytesRep (rep c)).holds (f.run #[v,j,m,.erased],store) _
  rcases hv with ⟨bs,eq,sz,view,ret,shape⟩|⟨why,eq⟩
  · change v = .bytes bs at eq
    subst v
    rcases hj with ⟨n,eq,bound,hn⟩|⟨why,eq⟩
    · change j = .nat n at eq
      subst j
      rcases scalar hm with ⟨k,rfl⟩|⟨why,rfl⟩
      · have eq : f.run #[.bytes bs,.nat n,.nat k,.erased] =
            (if k ≥ 256 then Value.stuck ``ByteArray.set
             else if h : n < bs.size then .bytes (bs.set n k.toUInt8 h) else .stuck ``ByteArray.set) := by
          apply ArrayEdit.linked hf
          rw [show builtin? ``ByteArray.set = bytePrim? ``ByteArray.set from rfl]
          simp [bytePrim?,prim,Prim.run]
        rw [eq]
        split
        · exact .inr ⟨_,rfl⟩
        · rename_i small
          split
          · rename_i idx
            have rel := update ok limit (ρ.read_closed a) (ρ.read_closed i) (ρ.read_closed z)
              (ρ.read_closed h) ret shape sz hn idx (Nat.lt_of_not_ge small)
              (ScalarType.restate (ty := byte) hm store)
            simp only [write,idx,dite_true] at rel
            exact rel
          · exact .inr ⟨_,rfl⟩
      · exact .inr ⟨_,ArrayEdit.linked hf rfl⟩
    · change j = .stuck why at eq
      subst j
      exact .inr ⟨_,ArrayEdit.linked hf rfl⟩
  · change v = .stuck why at eq
    subst v
    exact .inr ⟨_,ArrayEdit.linked hf rfl⟩

end Lean.Kernel.VM.Refinement.Bytes
