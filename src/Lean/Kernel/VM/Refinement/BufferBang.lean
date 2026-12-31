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

/-! A defaulting byte read must use the active inhabitant of UInt8. -/

namespace Lean.Kernel.VM.Refinement.Bytes
open Lean Derive
open Soundness (Closed slots slots_closed fill fill_closed run_ok)

variable {c : Context} {s : Store} {b : ByteArray} {v : Spec.Value}
  {t i : Spec.Term} {n : Nat}

def fallback : Pattern := .const ``instInhabitedUInt8 0

def checkZero (c : Context) : Bool := Id.run do
  let run := Derive.run c.env c.limit []
  let some (.ctor ``Inhabited.mk [x]) := run fallback | return false
  let some (.ctor ``UInt8.ofBitVec [y]) := run x | return false
  let some (.ctor ``BitVec.ofFin [z]) := run y | return false
  let some (.ctor ``Fin.mk [a,h]) := run z | return false
  return y.bounded 0 && z.bounded 0 && a.bounded 0 && h.bounded 0 && decide (run a = some (.num 0))

theorem zero (ok : checkZero c) :
    ∃ u, Returns c (.const ``instInhabitedUInt8 0) [] (.ctor ``Inhabited.mk [u]) ∧
      (rep c).holds (.nat 0,s) u := by
  simp only [checkZero,Id.run,pure] at ok
  split at ok <;> try contradiction
  rename_i x hx
  split at ok <;> try contradiction
  rename_i y hy
  split at ok <;> try contradiction
  rename_i z hz
  split at ok <;> try contradiction
  rename_i a h ha
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨cy,cz⟩,ca⟩,ch⟩,ok⟩ := ok
  have cl : ∀ i, Closed ((fun _ : Nat => Spec.Term.stuck) i) := fun _ _ _ => rfl
  have empty : Soundness.holds c.model (fun _ => .stuck) [] := by simp [Soundness.holds]
  refine ⟨_,.of_gives (run_ok cl empty hx ⟨0,fun _ _ => rfl⟩),
    .inl ⟨_,[],.of_gives (run_ok cl empty hy ⟨0,fun _ _ => rfl⟩),.one (by intro h; cases h) (fill_closed cl cy),
      .inl ⟨_,[],.of_gives (run_ok cl empty hz ⟨0,fun _ _ => rfl⟩),.one (by intro h; cases h) (fill_closed cl cz),
        .inl ⟨_,[fill (fun _ => .stuck) h],.of_gives (run_ok cl empty ha ⟨0,fun _ _ => rfl⟩),
          .mkFin (fill_closed cl ca) (fill_closed cl ch),
          .inl ⟨_,rfl,by decide,.of_gives (run_ok cl empty (of_decide_eq_true ok)
            ⟨0,fun _ _ => rfl⟩)⟩⟩⟩⟩⟩

def bang : Pattern :=
  .app (field ``GetElem?.getElem! ``Array.instGetElem?NatLtSize) fallback

def bangBody : Pattern := .lam (.lam (.app (.app bang (.var 1)) (.var 0)))

def checkBang (c : Context) : Bool :=
  checkByte c && checkZero c && ArrayDefault.checkBang c ``Array.get!Internal &&
  ArrayAccess.bang c ``Array.instGetElem?NatLtSize &&
  testHandler c ``ByteArray.get! [.hole 4,.hole 2] [.hole 5,.hole 2] bangBody

theorem read_value (b : ByteArray) (i : Nat) :
    Value.nat (read b i) = (unpack b).getD i (.nat 0) := by
  unfold read Array.getD
  simp only [unpack_size]
  split <;> try rfl
  rename_i h
  change _ = (unpack b)[i]'(by rw [unpack_size]; exact h)
  simp only [unpack,Array.getElem_map]
  rfl

theorem getBang (ok : checkBang c) (limit : EnoughBytes c)
    (ct : Closed t) (ci : Closed i) (ret : Returns c t [] v) (shape : Buffer (rep c) b v)
    (small : b.size ≤ maxItems) (idx : Returns c i [] (.nat n)) (bound : Scalar.bounded n) :
    (rep c).holds (.nat (read b n),s) (apps (.const ``ByteArray.get! 0) [t,i]) := by
  simp only [checkBang,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨checked,inh⟩,access⟩,getter⟩,handler⟩ := ok
  obtain ⟨u,cu,view,data⟩ := expose checked limit shape
  let k := fill (fun _ => t) bangBody
  have ck : Closed k := fill_closed (σ := fun _ => t) (fun _ => ct) (p := bangBody) rfl
  have cl := slots_closed ct ct ci ct ct cu ct k ck
  apply ArrayGet.AtHead.scalar byte (handler_ok handler rfl cl ret view rfl)
  let f := fill (fun _ => t) bang
  have beta : Reduces c (apps k [u,i]) (Spec.subst (Spec.subst (apps f [.var 1,.var 0]) u 1) i) :=
    (Reduces.raw.app i).trans Reduces.raw
  have cf : Closed f := fill_closed (σ := fun _ => t) (fun _ => ct) (p := bang) rfl
  apply (rep c).expand beta
  simp [apps,Spec.subst,cf _ _,cu _ _]
  rw [read_value]
  apply (rep c).expand (ArrayAccess.dispatchBang (coll := fill (fun _ => t) arrayTy)
    (idx := .const ``Nat 0) (elem := .const ``UInt8 0) (valid := fill (fun _ => t) valid)
    (a := .const ``UInt8 0) (z := .const ``instInhabitedUInt8 0) (i := i)
    getter (fun _ _ => rfl) cu (fun _ _ => rfl))
  exact ArrayDefault.getBang access (.scalar byte) (fun _ _ => rfl) cu ci (fun _ _ => rfl)
    (data s) idx (by rw [unpack_size]; exact ArrayEdit.bytes limit small)
    (ArrayDefault.succBytes limit bound) (fun _ => zero inh)

end Lean.Kernel.VM.Refinement.Bytes
