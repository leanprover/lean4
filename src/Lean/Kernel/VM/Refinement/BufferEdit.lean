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

end Lean.Kernel.VM.Refinement.Bytes
