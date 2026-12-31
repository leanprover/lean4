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
import all Lean.Kernel.VM.Refinement.Unsigned
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

/-!
Derive word operations from projections of the constructor fields.
-/

namespace Lean.Kernel.VM.Refinement.Unsigned
open Lean Derive Wrapper
open Soundness (Closed Gives fill run_ok holds)


variable {c : Context} {σ : Nat → Spec.Term} {w : Width} {pat : Pattern} {s : Store}

def readLayers (c : Context) (layers : List Layer) (i : Nat) (x : Pattern) : Bool :=
  layers.all (Layer.valid c) &&
    decide (Derive.run c.env c.limit [] x = some (.jump (projected layers (.hole i))))

theorem projectLayers {layers : List Layer} {v : Value} {i : Nat} (ok : readLayers c layers i pat) (cl : ∀ i, Closed (σ i))
    (arg : (stack layers (NatRep c)).holds (v,s) (σ i)) (live : ∀ why, v ≠ .stuck why) :
    ∃ a, v = .nat a ∧ Scalar.bounded a ∧ Returns c (fill σ pat) [] (.nat a) := by
  simp only [readLayers, Bool.and_eq_true, decide_eq_true_eq] at ok
  have data := peelAll (σ := σ) (x := .hole i) (P := NatRep c) ok.1 arg live
  rcases data with ⟨a, ev, fit, ret⟩ | ⟨reason, ev⟩
  · exact ⟨a, ev, fit, .of_gives (run_ok (ctx := c.model) cl (by simp [holds]) ok.2 ret.gives)⟩
  · exact False.elim (live reason ev)

abbrev read (c : Context) (w : Width) := readLayers c w.layers

theorem project {v : Value} {i : Nat} (ok : read c w i pat) (cl : ∀ i, Closed (σ i))
    (arg : (w.ty.rep c).holds (v,s) (σ i)) (live : ∀ why, v ≠ .stuck why) :
    ∃ a, v = .nat a ∧ Scalar.bounded a ∧ Returns c (fill σ pat) [] (.nat a) :=
  projectLayers ok cl (by rwa [Width.rep] at arg) live

-- Validate a type class operation with two symbolic operands. The dictionary
-- itself must be independent of both operands.
def operation (c : Context) (name : Name) (f : Pattern) : Bool :=
  decide (f.replace (fun _ => .stuck) = f) &&
  decide (Derive.run c.env c.limit [] (.app (.app f (.hole 4)) (.hole 5)) = some (.binary name))

theorem operation_ok {name : Name} {f a b : Pattern} (ok : operation c name f)
    (cl : ∀ i, Closed (σ i)) (ca : a.bounded 0) (cb : b.bounded 0) :
    Observes c (fill σ (.app (.app f a) b)) (bin name (fill σ a) (fill σ b)) := by
  intro v hv
  simp only [operation, Bool.and_eq_true, decide_eq_true_eq] at ok
  have empty : Closed .stuck := fun _ _ => rfl
  let τ := Soundness.slots .stuck .stuck .stuck .stuck (fill σ a) (fill σ b) .stuck
  have ct : ∀ i, Closed (τ i) := Soundness.slots_closed empty empty empty empty
    (Soundness.fill_closed cl ca) (Soundness.fill_closed cl cb) empty
  have same : fill σ f = fill τ f := by
    rw [← ok.1, Soundness.fill_replace, Soundness.fill_replace]
    rfl
  change Returns c (.app (.app (fill σ f) _) _) [] v
  rw [same]
  obtain ⟨k, hk⟩ := hv.unapp.unapp.eventually
  exact .of_gives (run_ok (ctx := c.model) ct (by simp [holds]) ok.2
    ⟨k, fun m hm => hk (m+1) (by omega)⟩)

-- These operations preserve the size bound without a final reduction modulo 2^w.
inductive Plain where
  | land | lor | xor | div | mod

def Plain.name : Plain → Name
  | .land => ``Nat.land
  | .lor => ``Nat.lor
  | .xor => ``Nat.xor
  | .div => ``Nat.div
  | .mod => ``Nat.mod

def Plain.fn : Plain → Nat → Nat → Nat
  | .land => (· &&& ·)
  | .lor => (· ||| ·)
  | .xor => (· ^^^ ·)
  | .div => (· / ·)
  | .mod => (· % ·)

theorem Plain.bound (op : Plain) {x y : Nat} (hx : Scalar.bounded x) (hy : Scalar.bounded y) :
    Scalar.bounded (op.fn x y) := by
  rw [bounded_iff] at hx hy ⊢
  cases op with
  | land => exact Nat.lt_of_le_of_lt (Nat.and_le_left ..) hx
  | lor => exact Nat.or_lt_two_pow hx hy
  | xor => exact Nat.xor_lt_two_pow hx hy
  | div => exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) hx
  | mod => exact Nat.lt_of_le_of_lt (Nat.mod_le ..) hx

def Plain.check (op : Plain) (c : Context) (layers : List Layer) (p : Pattern) : Bool := Id.run do
  let some (.app (.app f a) b) := Wrapper.extract c layers p | return false
  return readLayers c layers 0 a && readLayers c layers 1 b &&
    a.bounded 0 && b.bounded 0 && operation c op.name f

def Plain.run (op : Plain) (x y : Nat) : Value := .nat (op.fn x y)

def Plain.apply (op : Plain) : Value → Value → Value
  | .nat x, .nat y => op.run x y
  | _, _ => .stuck `expectedNat

theorem Plain.sound {v u : Value} {s' : Store} {op : Plain} {ls : List Layer}
    (ok : op.check c ls pat) (limit : EnoughBytes c) (cl : ∀ i, Closed (σ i))
    (ha : (stack ls (NatRep c)).holds (v,s) (σ 0)) (hb : (stack ls (NatRep c)).holds (u,s') (σ 1))
    (va : ∀ why, v ≠ .stuck why) (vb : ∀ why, u ≠ .stuck why) :
    (stack ls (NatRep c)).holds (binaryResult op.apply v u,s') (fill σ pat) := by
  simp only [check, Id.run, pure] at ok
  split at ok <;> try contradiction
  rename_i f a b layers
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨left,right⟩,ca⟩,cb⟩,name⟩ := ok
  obtain ⟨x, rfl, fx, hx⟩ := projectLayers left cl ha va
  obtain ⟨y, rfl, fy, hy⟩ := projectLayers right cl hb vb
  have fit := op.bound fx fy
  have ret : Returns c (bin op.name (fill σ a) (fill σ b)) [] (.nat (op.fn x y)) :=
    .binary (op := fun a b => Spec.numeral c.limit (op.fn a b)) (by cases op <;> rfl)
      hx hy (numeral_ok limit fit)
  exact Wrapper.pack (P := NatRep c) (v := op.run x y) (s := s') layers cl (.inl ⟨_, rfl, fit,
    operation_ok name cl ca cb ret⟩)

end Lean.Kernel.VM.Refinement.Unsigned
