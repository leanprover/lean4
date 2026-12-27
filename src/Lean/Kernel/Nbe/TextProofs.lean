/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.Nbe.Builtin
import all Lean.Kernel.Nbe.BuiltinProofs
import all Lean.Kernel.Nbe.LoopProofs
import all Lean.Kernel.Nbe.Spec
import all Lean.Kernel.Nbe.Derive
import all Lean.Kernel.Nbe.DeriveProofs
import Init.ByCases
import all Lean.Kernel.Nbe.Basic
import all Lean.Expr  -- unfold mkConst for the expansion of byte array literals
import all Lean.Kernel.Nbe.Number
import all Lean.Kernel.Nbe.Machine
import all Lean.Kernel.Nbe.MachineProofs

import all Lean.Kernel.Nbe.Simulation
import all Lean.Kernel.Nbe.ScalarProofs

import all Lean.Kernel.Nbe.MissProofs
import all Lean.Kernel.Nbe.ByteEq

/-!
Relate the fields of the string constructor to the UTF-8 bytes of a computed string.
-/

namespace Lean.Kernel.Nbe.Soundness
open Machine Derive NumericProof

namespace TextProof
open Machine.ByteEq

variable {ctx : Context} {σ : Nat → Spec.Term} {c : Case} {p : Pattern}
  {t u : Spec.Term} {x y : String} {a b : UInt8}

def inputs (x y : String) (a b : UInt8) (t u : Spec.Term) : Nat → Spec.Term
  | 0 => t
  | 1 => u
  | 12 => .lit (.strVal x)
  | 13 => .lit (.strVal y)
  | 2 => .lit (.byteArrayVal x.toUTF8)
  | 3 => .lit (.byteArrayVal y.toUTF8)
  | 4 => .proj ``ByteArray 0 (.lit (.byteArrayVal x.toUTF8))
  | 5 => .proj ``ByteArray 0 (.lit (.byteArrayVal y.toUTF8))
  | 6 => .byteList x.toUTF8 0
  | 7 => .byteList y.toUTF8 0
  | 8 => .lit (.natVal a.toNat)
  | 9 => .lit (.natVal b.toNat)
  | 10 => .byteList x.toUTF8 1
  | 11 => .byteList y.toUTF8 1
  | _ => .stuck

theorem closed (x y : String) (a b : UInt8) (ht : Closed t) (hu : Closed u) (i : Nat) : Closed (inputs x y a b t u i) := by
  unfold inputs
  split <;> first | exact ht | exact hu | intro _ _; rfl

theorem cons (ctx : Context) (h : x.toUTF8[0]? = some a) :
    Gives (call ctx (.byteList x.toUTF8 0) []) (.ctor ``List.cons
      [MissProof.byteTerm a, .byteList x.toUTF8 1]) := by
  rw [getElem?_def] at h
  split at h <;> try contradiction
  rename_i hlt
  cases h
  have hz : 0 < x.utf8ByteSize := hlt
  exact .step ⟨0,fun _ _ => by simp [Spec.step,hz,MissProof.byteTerm]⟩

theorem decode_ok (ht : Gives (call ctx t []) (.str x)) (hu : Gives (call ctx u []) (.str y))
    (hx : x.toUTF8[0]? = some a) (hy : y.toUTF8[0]? = some b) :
    holds ctx (inputs x y a b t u) (decode 0 ++ decode 1) := by
  intro d hd
  simp [ByteEq.decode] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨.str x, ht,fun _ => rfl⟩
  · exact ⟨.bytes x.toUTF8, .step ⟨0,fun _ _ => rfl⟩,fun _ => rfl⟩
  · exact ⟨.ctor ``Array.mk [.byteList x.toUTF8 0], ⟨2,fun n h => by
      obtain _ | _ | n := n <;> first | omega | simp [job,inputs,call,Spec.eval,Spec.step,Spec.project]⟩,fun _ => rfl⟩
  · exact ⟨_,cons ctx hx,fun _ => rfl⟩
  · exact ⟨.str y, hu,fun _ => rfl⟩
  · exact ⟨.bytes y.toUTF8, .step ⟨0,fun _ _ => rfl⟩,fun _ => rfl⟩
  · exact ⟨.ctor ``Array.mk [.byteList y.toUTF8 0], ⟨2,fun n h => by
      obtain _ | _ | n := n <;> first | omega | simp [job,inputs,call,Spec.eval,Spec.step,Spec.project]⟩,fun _ => rfl⟩
  · exact ⟨_,cons ctx hy,fun _ => rfl⟩

end TextProof

end Lean.Kernel.Nbe.Soundness
