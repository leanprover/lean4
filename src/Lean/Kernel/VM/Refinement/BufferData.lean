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
import all Lean.Kernel.VM.Refinement.FieldRules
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

/-! The array projection of a byte array exposes a spine of UInt8 values. -/

namespace Lean.Kernel.VM.Refinement
open Lean Derive
open Soundness (Closed slots slots_closed fill run_ok)

variable {c : Context} {p : Program} {s : Store} {id : Nat} {b : ByteArray}
  {Γ : List Slot} {a : Expr} {x : Code} {t : Spec.Term}

namespace Bytes

def checkByte (c : Context) : Bool :=
  Unsigned.check c width (.app (.const ``UInt8.ofNat 0) (.hole 0)) (.hole 0)

def literal (v : UInt8) := Spec.Term.app (.const ``UInt8.ofNat 0) (.lit (.natVal v.toNat))

theorem byte_ok (ok : checkByte c) (limit : EnoughBytes c) (v : UInt8) :
    (rep c).holds (.nat v.toNat,s) (literal v) := by
  have bound : v.toNat ≤ maxItems := Nat.le_trans (Nat.le_of_lt v.toNat_lt) (by decide)
  have he : Scalar.bits 8 v.toNat = .nat v.toNat := by
    change Value.nat (v.toNat % (2^8)) = _
    rw [Nat.mod_eq_of_lt v.toNat_lt]
  rw [← he]
  exact Unsigned.convert (n := v.toNat) (σ := fun _ => .lit (.natVal v.toNat))
    ok limit (fun _ _ _ => rfl) (fun _ _ => rfl) ⟨1,rfl⟩ (ArrayEdit.fits bound)

theorem unpack_size (b : ByteArray) : (unpack b).size = b.size := by
  simp [unpack]

theorem spine (ok : checkByte c) (limit : EnoughBytes c) (i : Nat) :
    ArrayOps.Spine c.model (fun x u => (rep c).holds (x,s) u)
      ((unpack b).toList.drop i) none (.byteList b i) := by
  have len : (unpack b).toList.length = b.size := by rw [Array.length_toList,unpack_size]
  by_cases h : i < b.size
  case neg =>
    rw [List.drop_eq_nil_of_le (by omega)]
    exact .nil (.step ⟨0,fun _ _ => by simp [Spec.step,h]⟩)
  case pos =>
    have lt : i < (unpack b).toList.length := by omega
    have eq : (unpack b).toList[i] = .nat b[i].toNat := by
      rw [Array.getElem_toList]
      simp only [unpack,Array.getElem_map]
      rfl
    rw [List.drop_eq_getElem_cons lt,eq]
    exact .cons (byte_ok ok limit b[i]) (fun _ _ => rfl) (fun _ _ => rfl)
      (.step ⟨0,fun _ _ => by simp [Spec.step,h,literal]⟩) (spine ok limit (i+1))
termination_by b.size - i
decreasing_by omega

theorem literalData (ok : checkByte c) (limit : EnoughBytes c)
    (ret : Returns c t [] (.bytes b)) :
    (ArrayRep (rep c)).holds (.array (unpack b),s) (.proj ``ByteArray 0 t) := by
  refine ⟨[.byteList b 0],?_,_,_,rfl,rfl,fun _ _ => rfl,?_⟩
  · obtain ⟨k,hk⟩ := ret.eventually
    exact ⟨k+1,by simp [Spec.eval,Spec.step,hk k (Nat.le_refl k),Spec.project]⟩
  · exact spine ok limit 0

def checkDataField (c : Context) : Bool :=
  checkByte c && ArrayAccess.first c ``ByteArray.mk ``ByteArray

def checkData (c : Context) : Bool :=
  checkDataField c &&
  decide (Derive.run c.env c.limit [] (.app (.const ``ByteArray.data 0) (.hole 4)) =
    some (.jump (.proj ``ByteArray 0 (.hole 4))))

theorem dataField {v : Spec.Value} (ok : checkDataField c) (limit : EnoughBytes c)
    (ret : Returns c t [] v) (shape : Buffer (rep c) b v) :
    (ArrayRep (rep c)).holds (.array (unpack b),s) (.proj ``ByteArray 0 t) := by
  simp only [checkDataField,Bool.and_eq_true] at ok
  cases shape with
  | literal => exact literalData ok.1 limit ret
  | array _ storage => exact (ArrayRep (rep c)).expand (ArrayAccess.project ok.2 ret) (storage s)

theorem data {v : Spec.Value} (ok : checkData c) (limit : EnoughBytes c) (ct : Closed t)
    (ret : Returns c t [] v) (shape : Buffer (rep c) b v) :
    (ArrayRep (rep c)).holds (.array (unpack b),s) (.app (.const ``ByteArray.data 0) t) := by
  simp only [checkData,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨ts,head,fields⟩ := dataField (s := s) ok.1 limit ret shape
  exact ⟨ts,namedField ok.2 ct head,fields⟩

end Bytes

theorem NatCode.bytesField (fields : FieldRules p)
    (ok : Bytes.checkDataField c) (src : NatCode c p Γ x a .bytes) :
    NatCode c p Γ (.proj ``ByteArray 0 x) (.proj ``ByteArray 0 a) (.array Bytes.byte) := by
  apply NatCode.ofSucc
  intro env ρ limit slots d s valid
  rw [eval.eq_def]
  simp only [exposeSlot_demand]
  apply Realizes.tick
  refine Realizes.bind (src.demand.sound limit slots d _ valid) ?_ ?_
  · intro v
    split
    · exact .pure _
    · split <;> exact .pure _
  intro v store hv _
  obtain ⟨h, prev⟩ := hv
  rcases h with ⟨bs,eq,sz,view,ret,shape⟩ | ⟨why,eq⟩
  · change v = .bytes bs at eq
    cases eq
    simp only [fields.bytes]
    exact ⟨.inl ⟨_,rfl,by rw [Bytes.unpack_size]; exact sz,
      Bytes.dataField ok limit ret shape⟩,prev⟩
  · change v = .stuck why at eq
    cases eq
    simp only [fields.stuck]
    exact ⟨.inr ⟨_,rfl⟩,prev⟩

theorem NatCode.bytesProj (fields : FieldRules p)
    (ok : Bytes.checkData c) (src : NatCode c p Γ x a .bytes) :
    NatCode c p Γ (.proj ``ByteArray 0 x) (.app (.const ``ByteArray.data []) a) (.array Bytes.byte) := by
  simp only [Bytes.checkData,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact .expand (b := .proj ``ByteArray 0 a) (fun ρ _ => Bytes.namedField ok.2 (ρ.read_closed a))
    (.bytesField fields ok.1 src)

end Lean.Kernel.VM.Refinement
