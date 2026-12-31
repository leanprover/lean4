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

import all Lean.Kernel.VM.Refinement.BufferData
import all Lean.Kernel.VM.Refinement.ArrayAppend
import all Lean.Kernel.VM.Refinement.Decision

/-! Byte-array size uses the primitive on literals and the active declaration on constructors. -/

namespace Lean.Kernel.VM.Refinement.Bytes
open Lean Derive
open Soundness (Closed slots slots_closed fill fill_closed run_ok)

variable {c : Context} {s : Store} {b : ByteArray} {t u : Spec.Term}

def unwrap : Assumption := ⟨.call 4 [],``ByteArray.mk,[.hole 5]⟩
def u8 : Pattern := .const ``UInt8 0
def sizeBody : Pattern := .lam (.app (.app (.const ``Array.size 1) u8) (.var 0))

def checkSize (c : Context) : Bool :=
  match c.env.find? ``ByteArray.size with
  | some (.defnInfo d) =>
    d.safety == .safe && d.levelParams.isEmpty && ArrayEdit.checkSize c &&
    match batch [] d.value [.hole 4] with
    | (.app f handler, []) =>
      decide (handler = sizeBody) &&
      decide (Derive.run c.env c.limit [unwrap] (.app f (.hole 3)) = some (.call 3 [.hole 5]))
    | _ => false
  | _ => false

theorem sizeLiteral (limit : EnoughBytes c) (ret : Returns c t [] (.bytes b))
    (small : b.size ≤ maxItems) : Returns c (.app (.const ``ByteArray.size 0) t) [] (.nat b.size) := by
  obtain ⟨k,hk⟩ := ret.eventually
  apply Returns.app
  refine ⟨k+1,?_⟩
  simp [Spec.eval,Spec.step,Spec.constant,Spec.primitive?,hk k (Nat.le_refl k),
    numeral_ok limit (ArrayEdit.fits small)]

theorem sizeBuffer (ok : checkSize c) (limit : EnoughBytes c) (ct : Closed t) (cu : Closed u)
    (ret : Returns c t [] (.ctor ``ByteArray.mk [u])) (small : b.size ≤ maxItems)
    (data : (ArrayRep (rep c)).holds (.array (unpack b),s) u) :
    Returns c (.app (.const ``ByteArray.size 0) t) [] (.nat b.size) := by
  unfold checkSize at ok
  split at ok <;> try contradiction
  rename_i d hd
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨safe,arity⟩,check⟩,body⟩ := ok
  split at body <;> try contradiction
  rename_i f handler eq
  simp only [Bool.and_eq_true,decide_eq_true_eq] at body
  obtain ⟨rfl,head⟩ := body
  have empty : Closed .stuck := fun _ _ => rfl
  let k := Spec.Term.lam (.app (.app (.const ``Array.size 1) (.const ``UInt8 0)) (.var 0))
  have ck : Closed k := fill_closed (σ := fun _ => .stuck) (fun _ => empty) (p := sizeBody) rfl
  let σ := slots t t t k t u t
  have cl : ∀ i, Closed (σ i) := slots_closed ct ct ct ck ct cu ct
  have arr := Append.size check limit (a := .const ``UInt8 0) (fun _ _ => rfl) cu data
    (by rw [unpack_size]; exact small)
  rw [unpack_size] at arr
  have call : Returns c k [u] (.nat b.size) := by
    obtain ⟨i,hi⟩ := arr
    exact ⟨i+1,by simpa [Spec.eval,Spec.step,k,Spec.subst,apps] using hi⟩
  have source : Returns c (Spec.term d.value) [t] (.nat b.size) := by
    refine .of_gives (Soundness.batch_nil cl d.value [.hole 4] ?_)
    rw [eq]
    apply run_ok (ctx := c.model) cl _ head call.gives
    intro w hw
    simp only [List.mem_singleton] at hw
    subst w
    exact ⟨_,ret.gives,fun _ => rfl⟩
  obtain ⟨i,hi⟩ := ret.eventually
  obtain ⟨j,hj⟩ := source.eventually
  apply Returns.app
  refine ⟨max i j + 1,?_⟩
  simp [Spec.eval,Spec.step,Spec.constant,Spec.primitive?,Spec.unfoldBytes,
    hi _ (Nat.le_max_left i j),hd,safe,arity,guard,hj _ (Nat.le_max_right i j)]

theorem size (store : Store) {v : Spec.Value} (ok : checkSize c) (limit : EnoughBytes c)
    (ct : Closed t) (small : b.size ≤ maxItems) (ret : Returns c t [] v)
    (shape : Buffer (rep c) b v) :
    Returns c (.app (.const ``ByteArray.size 0) t) [] (.nat b.size) := by
  cases shape with
  | literal => exact sizeLiteral limit ret small
  | array cu data => exact sizeBuffer ok limit ct cu ret small (data store)

end Lean.Kernel.VM.Refinement.Bytes

namespace Lean.Kernel.VM.Refinement
open Lean

variable {c : Context} {p : Program} {id : Nat} {Γ : List Slot} {a i : Expr} {x y : Code}

theorem NatCode.bytesSize (link : GeneralLink p id ``ByteArray.size 1)
    (ok : Bytes.checkSize c) (src : NatCode c p Γ x a .bytes) :
    NatCode c p Γ (.call id #[x]) (.app (.const ``ByteArray.size []) a) .nat := by
  refine strictOne link src ?_
  intro t limit ct v store f hv hf
  rcases hv with ⟨bs,eq,sz,view,ret,shape⟩|⟨why,eq⟩
  · change v = .bytes bs at eq
    subst v
    exact .inl ⟨_,ArrayEdit.linked hf rfl,ArrayEdit.fits sz,Bytes.size store ok limit ct sz ret shape⟩
  · change v = .stuck why at eq
    subst v
    exact .inr ⟨_,ArrayEdit.linked hf rfl⟩

end Lean.Kernel.VM.Refinement
