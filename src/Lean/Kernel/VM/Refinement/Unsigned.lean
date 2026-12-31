/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.Wrapper
import all Lean.Kernel.VM.Refinement.Word
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

/-! Validate the width and payload of a fixed-width literal using its BitVec definition. -/

namespace Lean.Kernel.VM.Refinement.Unsigned
open Lean Derive Wrapper
open Soundness (Closed Gives fill run_ok holds slots slots_closed)

structure Width where
  wrappers : List Layer
  bits : Nat

def Width.layers (w : Width) := w.wrappers ++ [bv, fin]

def Width.ty (w : Width) : ScalarType := w.wrappers.foldr ScalarType.wrap Word.ty

theorem Width.rep (w : Width) (c : Context) :
    w.ty.rep c = stack w.layers (NatRep c) := by
  unfold Width.ty Width.layers stack
  rw [List.foldr_append]
  induction w.wrappers with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.foldr_cons]
    change Wrapped l _ = Wrapped l _
    rw [ih]
    rfl

def check (c : Context) (w : Width) (src arg : Pattern) : Bool := Id.run do
  let some (.app (.app (.const ``BitVec.ofNat 0) k) x) :=
      Wrapper.extract c w.wrappers src | return false
  return decide (x = arg) && k.bounded 0 &&
    decide (Derive.run c.env c.limit [] k = some (.num w.bits)) && Word.checkNat c

variable {c : Context} {σ : Nat → Spec.Term} {w : Width} {pat arg : Pattern} {s : Store}

theorem convert {n : Nat} (ok : check c w pat arg) (limit : EnoughBytes c)
    (cl : ∀ i, Closed (σ i)) (ca : Closed (fill σ arg))
    (input : Returns c (fill σ arg) [] (.nat n)) (small : Scalar.bounded n) :
    (w.ty.rep c).holds (Scalar.bits w.bits n,s) (fill σ pat) := by
  simp only [check, Id.run, pure] at ok
  split at ok <;> try contradiction
  rename_i k x h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨rfl,b⟩,width⟩,bits⟩ := ok
  have size : Returns c (fill σ k) [] (.nat w.bits) :=
    .of_gives (run_ok (ctx := c.model) cl (by simp [holds]) width ⟨0,fun _ _ => rfl⟩)
  have empty : Closed .stuck := fun _ _ => rfl
  rw [Width.rep, Width.layers, stack, List.foldr_append]
  exact Wrapper.pack (P := Word.ty.rep c) h cl (Word.ofNat limit bits
    (slots_closed (Soundness.fill_closed cl b) ca empty empty empty empty empty) size input small)

theorem codeAt {p : Program} {Γ : List Slot} {i : Nat} {x : Code} {e a : Expr}
    {pat arg : Pattern} (ok : check c w pat arg)
    (shape : ∀ ρ : Locals, fill (holeValues ρ a e) pat = ρ.read e ∧ fill (holeValues ρ a e) arg = ρ.read a)
    (bound : i < p.decls.size)
    (impl : Implements p.decls[i]!.op (Scalar.unary (Scalar.bits w.bits)))
    (src : NatCode c p Γ x a .nat) : NatCode c p Γ (.call i #[x]) e w.ty := by
  apply NatCode.ofSucc
  intro env ρ limit bindings d s valid
  refine Realizes.unaryPrim valid bound impl
    (fun _ h => Realizes.demandOfEval (ty := .nat) h (src.ready limit bindings)) ?_
  intro v s' hv
  rcases hv with ⟨n, he, small, ret⟩ | ⟨why, he⟩
  · change v = .nat n at he
    subst v
    have result := convert (n := n) (s := s') ok limit (holeValues_closed ρ a e)
    rw [(shape ρ).1, (shape ρ).2] at result
    exact result (ρ.read_closed a) ret small
  · change v = .stuck why at he
    subst v
    exact w.ty.stuck _ _ _ _

theorem code {p : Program} {Γ : List Slot} {i : Nat} {x : Code} {e a : Expr}
    (ok : check c w (operator 0 e) (operator 0 a))
    (bound : i < p.decls.size)
    (impl : Implements p.decls[i]!.op (Scalar.unary (Scalar.bits w.bits)))
    (src : NatCode c p Γ x a .nat) : NatCode c p Γ (.call i #[x]) e w.ty := by
  apply codeAt ok _ bound impl src
  intro ρ
  exact ⟨operator_fill ρ a e e 0, operator_fill ρ a e a 0⟩

def width? (n : Name) :
    Option {w : Width // builtin? n = some (Scalar.unary (Scalar.bits w.bits))} :=
  match n with
  | ``UInt8.ofNat => some ⟨⟨[⟨``UInt8,``UInt8.ofBitVec⟩],8⟩,rfl⟩
  | ``Int8.ofNat => some ⟨⟨[⟨``Int8,``Int8.ofUInt8⟩,⟨``UInt8,``UInt8.ofBitVec⟩],8⟩,rfl⟩
  | ``UInt16.ofNat => some ⟨⟨[⟨``UInt16,``UInt16.ofBitVec⟩],16⟩,rfl⟩
  | ``Int16.ofNat => some ⟨⟨[⟨``Int16,``Int16.ofUInt16⟩,⟨``UInt16,``UInt16.ofBitVec⟩],16⟩,rfl⟩
  | ``UInt32.ofNat => some ⟨⟨[⟨``UInt32,``UInt32.ofBitVec⟩],32⟩,rfl⟩
  | ``Int32.ofNat => some ⟨⟨[⟨``Int32,``Int32.ofUInt32⟩,⟨``UInt32,``UInt32.ofBitVec⟩],32⟩,rfl⟩
  | ``UInt64.ofNat => some ⟨⟨[⟨``UInt64,``UInt64.ofBitVec⟩],64⟩,rfl⟩
  | ``Int64.ofNat => some ⟨⟨[⟨``Int64,``Int64.ofUInt64⟩,⟨``UInt64,``UInt64.ofBitVec⟩],64⟩,rfl⟩
  | _ => none

end Lean.Kernel.VM.Refinement.Unsigned
