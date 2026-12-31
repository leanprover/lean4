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

/-! Resolve the byte array lookup instance and expose the underlying array lookup. -/

namespace Lean.Kernel.VM.Refinement.Bytes
open Lean Derive
open Soundness (Closed slots slots_closed fill fill_closed run_ok)

variable {c : Context} {s : Store} {b : ByteArray} {v : Spec.Value}
  {t z i h : Spec.Term} {n : Nat} {x : Value}

def getter : Pattern :=
  .lam (.lam (.lam (.app (.app (.app (.const ``ByteArray.get 0) (.var 2)) (.var 1)) (.var 0))))

def checkGetter (c : Context) : Bool :=
  ArrayAccess.getterCheck c &&
  decide (Derive.run c.env c.limit [] (.const ``ByteArray.instGetElemNatUInt8LtSize 0) =
    some (.ctor ``GetElem.mk [getter]))

theorem dispatch {coll idx elem valid : Spec.Term} (ok : checkGetter c) (ct : Closed t) (ci : Closed i) :
    Reduces c (ArrayAccess.applyElem coll idx elem valid
      (.const ``ByteArray.instGetElemNatUInt8LtSize 0) t i h)
      (apps (.const ``ByteArray.get 0) [t,i,h]) := by
  simp only [checkGetter,Bool.and_eq_true,decide_eq_true_eq] at ok
  let σ : Nat → Spec.Term := fun _ => t
  have head : Returns c (.const ``ByteArray.instGetElemNatUInt8LtSize 0) []
      (.ctor ``GetElem.mk [fill σ getter]) :=
    .of_gives (run_ok (ctx := c.model) (σ := σ) (fun _ => ct)
      (by simp [Soundness.holds]) ok.2 ⟨0,fun _ _ => rfl⟩)
  apply (ArrayAccess.dispatch ok.1 head).trans
  have beta : Reduces c (apps (fill σ getter) [t,i,h])
      (Spec.subst (Spec.subst (Spec.subst
        (apps (.const ``ByteArray.get 0) [.var 2,.var 1,.var 0]) t 2) i 1) h) :=
    (((Reduces.raw.app i).trans Reduces.raw).app h).trans Reduces.raw
  simpa [apps, Spec.subst, ct _ _, ci _ _] using beta

def testHandler (c : Context) (name : Name) (args fields : List Pattern) (handler : Pattern) : Bool :=
  match c.env.find? name with
  | some (.defnInfo d) =>
    d.safety == .safe && d.levelParams.length == 0 &&
    match batch [] d.value args with
    | (.app f g,[]) =>
      decide (g = handler) &&
      decide (Derive.run c.env c.limit [unwrap] (.app f (.hole 7)) = some (.call 7 fields))
    | _ => false
  | _ => false

theorem handler_ok {name : Name} {args fields : List Pattern} {handler : Pattern} {σ : Nat → Spec.Term}
    (ok : testHandler c name args fields handler) (prim : Spec.primitive? c.env c.limit name 0 = none)
    (cl : ∀ i, Closed (σ i)) (ret : Returns c (σ 4) [] v)
    (view : ∀ ind, Soundness.shape ind v = some (``ByteArray.mk,[σ 5]))
    (eq : fill σ handler = σ 7) :
    ArrayOps.Reduces c.model (apps (.const name 0) (args.map (fill σ)))
      (apps (σ 7) (fields.map (fill σ))) := by
  unfold testHandler at ok
  split at ok <;> try contradiction
  rename_i d hd
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨safe,arity⟩,body⟩ := ok
  split at body <;> try contradiction
  rename_i f g source
  simp only [Bool.and_eq_true,decide_eq_true_eq] at body
  obtain ⟨rfl,head⟩ := body
  intro out ho
  apply Returns.gives
  apply (Returns.apps_iff _).mpr
  apply Reduces.delta prim hd arity (by
    cases h : d.safety <;> rw [h] at safe <;> first | contradiction | rfl)
  rw [List.append_nil]
  refine .of_gives (Soundness.batch_nil cl d.value args ?_)
  rw [source]
  have call := (Returns.apps_iff _).mp (Returns.of_gives ho)
  rw [List.append_nil] at call
  simp only [fill,eq]
  apply run_ok (ctx := c.model) cl _ head call.gives
  intro w hw
  simp only [List.mem_singleton] at hw
  subst w
  exact ⟨_,ret.gives,view⟩

def arrayTy := Pattern.app (.const ``Array 1) u8

def valid : Pattern := .lam (.lam
  (.app (.app (.app (.app (.const ``LT.lt 1) (.const ``Nat 0)) (.const ``instLTNat 0))
    (.var 0)) (.app (.app (.const ``Array.size 1) u8) (.var 1))))

def field (name inst : Name) : Pattern :=
  .app (.app (.app (.app (.app (.const name 3) arrayTy)
    (.const ``Nat 0)) u8) valid) (.app (.const inst 1) u8)

def getBody : Pattern :=
  .lam (.lam (.lam (.app (.app (.app (field ``GetElem.getElem ``Array.instGetElemNatLtSize)
    (.var 2)) (.var 1)) (.var 0))))

def checkGet (c : Context) : Bool :=
  checkByte c && ArrayAccess.array c ``Array.instGetElemNatLtSize &&
  testHandler c ``ByteArray.get [.hole 4,.hole 2,.hole 3] [.hole 5,.hole 2,.hole 3] getBody

theorem get (ok : checkGet c) (limit : EnoughBytes c)
    (ct : Closed t) (ci : Closed i) (ch : Closed h)
    (ret : Returns c t [] v) (shape : Buffer (rep c) b v)
    (idx : Returns c i [] (.nat n)) (bound : n < b.size) :
    (rep c).holds (.nat b[n].toNat,s) (apps (.const ``ByteArray.get 0) [t,i,h]) := by
  simp only [checkGet,Bool.and_eq_true] at ok
  obtain ⟨u,cu,view,data⟩ := expose ok.1.1 limit shape
  let k := fill (fun _ => t) getBody
  have ck : Closed k := fill_closed (σ := fun _ => t) (fun _ => ct) (p := getBody) rfl
  have cl := slots_closed ct ct ci ch ct cu ct k ck
  apply ArrayGet.AtHead.scalar byte (handler_ok ok.2 rfl cl ret view rfl)
  let f := fill (fun _ => t) (field ``GetElem.getElem ``Array.instGetElemNatLtSize)
  have beta : Reduces c (apps k [u,i,h]) (Spec.subst (Spec.subst (Spec.subst
        (apps f [.var 2,.var 1,.var 0]) u 2) i 1) h) :=
    (((Reduces.raw.app i).trans Reduces.raw).app h).trans Reduces.raw
  have cf : Closed f := fill_closed (σ := fun _ => t) (fun _ => ct)
    (p := field ``GetElem.getElem ``Array.instGetElemNatLtSize) rfl
  apply (rep c).expand beta
  simp [apps,Spec.subst,cf _ _,cu _ _,ci _ _]
  have lt : n < (unpack b).size := by rw [unpack_size]; exact bound
  rw [show Value.nat b[n].toNat = (unpack b)[n] by simp only [unpack,Array.getElem_map]; rfl]
  exact ArrayAccess.getElem (a := .const ``UInt8 0)
    (coll := fill (fun _ => t) arrayTy) (idx := .const ``Nat 0) (elem := .const ``UInt8 0)
    (valid := fill (fun _ => t) valid) ok.1.2 (.scalar byte) (fun _ _ => rfl)
    cu ci ch (data s) idx lt

end Lean.Kernel.VM.Refinement.Bytes
