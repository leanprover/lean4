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

/-! Successful packing preserves the unsigned byte payload of every array element. -/

namespace Lean.Kernel.VM.Refinement.Bytes
open Lean Derive
open Soundness (Closed slots slots_closed fill run_ok)

variable {c : Context} {p : Program} {s : Store} {id : Nat} {b : ByteArray}
  {Γ : List Slot} {a : Expr} {x : Code} {t : Spec.Term}

theorem unpack_push (b : ByteArray) (v : UInt8) :
    unpack (b.push v) = (unpack b).push (.nat v.toNat) := by
  simp [unpack]

theorem packed (xs : Array Value) :
    (∃ b, pack xs = .bytes b ∧ unpack b = xs) ∨ ∃ why, pack xs = .stuck why := by
  suffices h : (∃ b, pack xs = .bytes b ∧ (unpack b).toList =
      (unpack (ByteArray.emptyWithCapacity xs.size)).toList ++ xs.toList) ∨
      ∃ why, pack xs = .stuck why by
    exact h.imp_left fun ⟨b,eq,seq⟩ => ⟨b,eq,Array.toList_inj.mp (by
      rw [show (unpack (ByteArray.emptyWithCapacity xs.size)).toList = [] by
        apply List.eq_nil_of_length_eq_zero; rw [Array.length_toList, unpack_size]; rfl, List.nil_append] at seq
      exact seq)⟩
  simp only [pack,← Array.forIn_toList,Id.run]
  generalize xs.toList = vs
  generalize ByteArray.emptyWithCapacity xs.size = b
  induction vs generalizing b with
  | nil => exact .inl ⟨b,rfl,(List.append_nil _).symm⟩
  | cons x vs ih =>
    rw [List.forIn_cons]
    cases x <;> try exact .inr ⟨_,rfl⟩
    rename_i n
    by_cases large : n ≥ 256
    · simp [large]
      exact ⟨_,rfl⟩
    · simp only [large,ite_false,pure_bind]
      obtain ⟨w,eq,seq⟩|⟨why,eq⟩ := ih (b.push n.toUInt8)
      · refine .inl ⟨w,eq,?_⟩
        rw [seq,unpack_push,Array.toList_push,List.append_assoc,List.singleton_append]
        simp [Nat.toUInt8,Nat.mod_eq_of_lt (Nat.lt_of_not_ge large)]
      · exact .inr ⟨why,eq⟩

def checkMk (c : Context) : Bool :=
  decide (Derive.run c.env c.limit [] (.app (.const ``ByteArray.mk 0) (.hole 4)) =
    some (.ctor ``ByteArray.mk [.hole 4]))

theorem mk (ok : checkMk c) (src : NatCode c p Γ x a (.array byte))
    (link : GeneralLink p id ``ByteArray.mk 1) :
    NatCode c p Γ (.call id #[x]) (.app (.const ``ByteArray.mk []) a) .bytes := by
  refine NatCode.strictOne link src ?_
  intro t limit ct v store f hv hf
  rcases hv with ⟨xs,eq,sz,arr⟩|⟨why,eq⟩
  · change v = .array xs at eq
    subst v
    rw [show f.run #[.array xs] = pack xs from ArrayEdit.linked hf rfl]
    obtain ⟨b,eq,seq⟩|⟨why,eq⟩ := packed xs
    · subst xs
      rw [unpack_size] at sz
      refine .inl ⟨b,eq,sz,_,.of_gives ?_,.array ct (arrayIndependent byte.independent arr)⟩
      exact run_ok (ctx := c.model) (σ := fun _ => t) (fun _ => ct)
        (by simp [Soundness.holds]) (of_decide_eq_true ok) ⟨0,fun _ _ => rfl⟩
    · exact .inr ⟨why,eq⟩
  · change v = .stuck why at eq
    subst v
    exact .inr ⟨_,ArrayEdit.linked hf rfl⟩

def empty := Pattern.app (.const ``Array.empty 1) u8

def checkEmpty (c : Context) (p : Pattern) : Bool :=
  Slice.checkEmpty c (.app (.const ``Array.empty 1) (.hole 0)) &&
    decide (Derive.run c.env c.limit [] p = some (.ctor ``ByteArray.mk [empty]))

theorem empty_ok {pat : Pattern} {σ : Nat → Spec.Term}
    (ok : checkEmpty c pat) (cl : ∀ i, Closed (σ i)) :
    (BytesRep (rep c)).holds (.bytes .empty,s) (fill σ pat) := by
  simp only [checkEmpty,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine .inl ⟨.empty,rfl,by decide,_,.of_gives ?_,
    .array (t := fill σ empty) (fun _ _ => rfl) ?_⟩
  · exact run_ok cl (by simp [Soundness.holds]) ok.2 ⟨0,fun _ _ => rfl⟩
  · intro store
    rw [show unpack ByteArray.empty = #[] by
      apply Array.eq_empty_of_size_eq_zero
      rw [unpack_size]
      rfl]
    exact Slice.empty_ok ok.1 (σ := fun _ => .const ``UInt8 0) (fun _ _ _ => rfl)

theorem capacity (ok : checkEmpty c (.app (.const ``ByteArray.emptyWithCapacity 0) (.hole 4)))
    (link : GeneralLink p id ``ByteArray.emptyWithCapacity 1) :
    NatCode c p Γ (.call id #[.erased]) (.app (.const ``ByteArray.emptyWithCapacity []) a) .bytes := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  apply Realizes.strictCall link
  refine Arguments.erased c valid .empty ?_
  intro store valid strict
  refine .nil ⟨rfl,strict,valid,?_⟩
  intro f hf
  change (BytesRep (rep c)).holds (f.run #[.erased],store) _
  rw [show f.run #[.erased] = .bytes .empty from ArrayEdit.linked hf rfl]
  exact empty_ok ok (σ := fun _ => ρ.read a) (fun _ => ρ.read_closed _)

end Lean.Kernel.VM.Refinement.Bytes
