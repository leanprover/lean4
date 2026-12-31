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

/-! Preserve the array of UInt8 values when adding or replacing a byte. -/

namespace Lean.Kernel.VM.Refinement.Bytes
open Lean Derive
open Soundness (Closed slots slots_closed fill fill_closed run_ok)

variable {c : Context} {s : Store} {b : ByteArray} {v : Spec.Value}
  {t z i : Spec.Term} {n a : Nat} {x : Value}

theorem expose (ok : checkByte c) (limit : EnoughBytes c)
    (shape : Buffer (rep c) b v) :
    ∃ u, Closed u ∧ (∀ ind, Soundness.shape ind v = some (``ByteArray.mk,[u])) ∧
      ∀ store, (ArrayRep (rep c)).holds (.array (unpack b),store) u := by
  cases shape with
  | literal =>
    exact ⟨.proj ``ByteArray 0 (.lit (.byteArrayVal b)), fun _ _ => rfl, fun _ => rfl,
      fun _ => literalData ok limit ⟨1,rfl⟩⟩
  | array cu data => exact ⟨_,cu,fun _ => rfl,data⟩

theorem scalar (base : (rep c).holds (x,s) z) : (∃ n, x = .nat n) ∨ ∃ e, x = .stuck e := by
  obtain ⟨_,_,_,_,h⟩|h := base
  · obtain ⟨_,_,_,_,h⟩|h := h
    · obtain ⟨_,_,_,_,h⟩|h := h
      · exact h.imp_left fun ⟨n,eq,_⟩ => ⟨n,eq⟩
      · exact .inr h
    · exact .inr h
  · exact .inr h

def push : Pattern := .app (.app (.const ``ByteArray.push 0) (.hole 4)) (.hole 3)
def pushed : Pattern := .app (.app (.app (.const ``Array.push 1) u8) (.hole 5)) (.hole 3)

def checkPush (c : Context) : Bool :=
  checkByte c && ArrayEdit.check c ``Array.push .push &&
    decide (Derive.run c.env c.limit [unwrap] push = some (.ctor ``ByteArray.mk [pushed]))

theorem push_ok (ok : checkPush c) (limit : EnoughBytes c)
    (ct : Closed t) (cz : Closed z) (ret : Returns c t [] v) (shape : Buffer (rep c) b v)
    (bound : b.size < maxItems) (small : a < 256) (item : (rep c).holds (.nat a,s) z) :
    (BytesRep (rep c)).holds (.bytes (b.push a.toUInt8),s) (apps (.const ``ByteArray.push 0) [t,z]) := by
  simp only [checkPush,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨u,cu,view,data⟩ := expose ok.1.1 limit shape
  have cl := slots_closed ct ct ct cz ct cu ct
  refine .inl ⟨_,rfl,by rw [ByteArray.size_push]; exact bound,_,.of_gives ?_,
    .array (t := fill _ pushed) (fill_closed cl (p := pushed) rfl) ?_⟩
  · apply run_ok (ctx := c.model) cl _ ok.2 ⟨0,fun _ _ => rfl⟩
    intro w hw
    simp only [List.mem_singleton] at hw
    subst w
    exact ⟨_,ret.gives,view⟩
  · intro store
    rw [unpack_push,show a.toUInt8.toNat = a by simp [Nat.toUInt8,Nat.mod_eq_of_lt small]]
    exact ArrayEdit.push ok.1.2 (a := .const ``UInt8 0) (fun _ _ => rfl) cu cz
      (data store) (ScalarType.restate (ty := byte) item store)

def write (b : ByteArray) (i a : Nat) :=
  if h : i < b.size then b.set i a.toUInt8 h else b

theorem unpack_write (b : ByteArray) (n a : Nat) (small : a < 256) :
    unpack (write b n a) = (unpack b).setIfInBounds n (.nat a) := by
  unfold write
  rw [Array.setIfInBounds_def]
  simp only [unpack_size]
  split
  · simp [unpack,ByteArray.data_set,Array.map_set,Nat.toUInt8,Nat.mod_eq_of_lt small]
  · rfl

theorem size_write (b : ByteArray) (n a : Nat) (small : a < 256) :
    (write b n a).size = b.size := by
  rw [← unpack_size,unpack_write b n a small, Array.size_setIfInBounds,unpack_size]

def set : Pattern := .app (.app (.app (.const ``ByteArray.set! 0) (.hole 4)) (.hole 2)) (.hole 3)
def updated : Pattern :=
  .app (.app (.app (.app (.const ``Array.set! 1) u8) (.hole 5)) (.hole 2)) (.hole 3)

def checkSet (c : Context) : Bool :=
  checkByte c && Update.check c ``Array.set! &&
    decide (Derive.run c.env c.limit [unwrap] set = some (.ctor ``ByteArray.mk [updated]))

theorem set_ok (ok : checkSet c) (limit : EnoughBytes c)
    (ct : Closed t) (ci : Closed i) (cz : Closed z) (ret : Returns c t [] v)
    (shape : Buffer (rep c) b v) (bound : b.size ≤ maxItems)
    (hn : Returns c i [] (.nat n)) (idx : Scalar.bounded n)
    (small : a < 256) (item : (rep c).holds (.nat a,s) z) :
    (BytesRep (rep c)).holds (.bytes (write b n a),s) (apps (.const ``ByteArray.set! 0) [t,i,z]) := by
  simp only [checkSet,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨u,cu,view,data⟩ := expose ok.1.1 limit shape
  have cl := slots_closed ct ct ci cz ct cu ct
  refine .inl ⟨_,rfl,by rw [size_write b n a small]; exact bound,_,.of_gives ?_,
    .array (t := fill _ updated) (fill_closed cl (p := updated) rfl) ?_⟩
  · apply run_ok (ctx := c.model) cl _ ok.2 ⟨0,fun _ _ => rfl⟩
    intro w hw
    simp only [List.mem_singleton] at hw
    subst w
    exact ⟨_,ret.gives,view⟩
  · intro store
    rw [unpack_write b n a small]
    exact Update.set ok.1.2 (a := .const ``UInt8 0) (fun _ _ => rfl) cu ci cz
      (data store) hn (ScalarType.restate (ty := byte) item store)
      (by rw [unpack_size]; exact ArrayEdit.bytes limit bound) (ArrayDefault.succBytes limit idx)

end Lean.Kernel.VM.Refinement.Bytes
