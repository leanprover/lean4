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
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.Wrapper
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

/-!
Validate the nested constructors and the reduction to `x % 2^w` separately.
The intermediate power can have one bit more than the VM's width limit.
-/

namespace Lean.Kernel.VM.Refinement.Word
open Lean Derive Wrapper
open Soundness (Closed Gives fill run_ok holds slots slots_closed)

def ty : ScalarType := .wrap bv (.wrap fin .nat)

def input : Pattern := .app (.app (.const ``BitVec.ofNat 0) (.hole 0)) (.hole 1)

def checkPow (c : Context) (q p : Pattern) : Bool :=
  match Derive.run c.env c.limit [] p with
  | some (.op ``Nat.pow [a,b]) =>
    decide (Derive.run c.env c.limit [] a = some (.num 2)) &&
      decide (b = q)
  | _ => false

def checkMod (c : Context) (p : Pattern) : Bool :=
  match Derive.run c.env c.limit [] p with
  | some (.op ``Nat.mod [a,b]) =>
    decide (Derive.run c.env c.limit [] a = some (.call 1 [])) && checkPow c (.hole 0) b
  | _ => false

def checkNat (c : Context) : Bool := Id.run do
  let some (.ctor ``BitVec.ofFin [f]) := Derive.run c.env c.limit [] input | return false
  let some (.ctor ``Fin.mk [a,h]) := Derive.run c.env c.limit [] f | return false
  return f.bounded 0 && a.bounded 0 && h.bounded 0 && checkMod c a

variable {c : Context} {σ : Nat → Spec.Term} {p : Pattern} {w x : Nat} {s : Store}

theorem power {q : Pattern} (limit : EnoughBytes c) (small : w ≤ Scalar.maxBits)
    (ok : checkPow c q p) (closed : ∀ i, Closed (σ i)) (width : Returns c (fill σ q) [] (.nat w)) :
    Returns c (fill σ p) [] (.nat (2^w)) := by
  unfold checkPow at ok
  split at ok
  · rename_i a b run
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    have two : Returns c (fill σ a) [] (.nat 2) :=
      .of_gives (run_ok (ctx := c.model) closed (by simp [holds]) ok.1 ⟨0,fun _ _ => rfl⟩)
    have exponent : Returns c (fill σ b) [] (.nat w) :=
      ok.2.symm ▸ width
    have ret : Returns c (bin ``Nat.pow (fill σ a) (fill σ b)) [] (.nat (2^w)) := by
      apply Returns.binary (n := ``Nat.pow) (op := fun a b =>
        if b > 0xffffffff || (a > 1 && Spec.numBytes a * b > c.limit) then none
        else Spec.numeral c.limit (a^b)) rfl two exponent
      have fits : Spec.numBytes (2^w) ≤ c.limit := by
        unfold EnoughBytes Scalar.maxBits at *
        simp only [Spec.numBytes,Nat.log2_two_pow]
        split <;> omega
      have prod := Nat.le_trans (Nat.mul_le_mul_left 8 small) (by rwa [Nat.mul_comm] : 8 * Scalar.maxBits ≤ c.limit)
      have cap := Nat.le_trans small (show Scalar.maxBits ≤ 0xffffffff by decide)
      simp [Spec.numeral, fits, show Spec.numBytes 2 = 8 by rfl, Nat.not_lt_of_ge prod, Nat.not_lt_of_ge cap]
    exact .of_gives (run_ok (ctx := c.model) closed (by simp [holds]) run ret.unapp.unapp.gives)
  · contradiction

theorem remainder (limit : EnoughBytes c) (small : w ≤ Scalar.maxBits)
    (ok : checkMod c p) (closed : ∀ i, Closed (σ i))
    (width : Returns c (σ 0) [] (.nat w)) (arg : Returns c (σ 1) [] (.nat x))
    (bound : Scalar.bounded x) :
    Returns c (fill σ p) [] (.nat (x % 2^w)) := by
  unfold checkMod at ok
  split at ok
  · rename_i a b run
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    have hx : Returns c (fill σ a) [] (.nat x) :=
      .of_gives (run_ok (ctx := c.model) closed (by simp [holds]) ok.1 arg.gives)
    have hy := power limit small ok.2 closed width
    have ret : Returns c (bin ``Nat.mod (fill σ a) (fill σ b)) [] (.nat (x % 2^w)) :=
      Returns.binary (op := fun x y => Spec.numeral c.limit (x%y)) rfl hx hy
        (numeral_ok limit (bounded_of_le bound (Nat.mod_le ..)))
    exact .of_gives (run_ok (ctx := c.model) closed (by simp [holds]) run ret.unapp.unapp.gives)
  · contradiction

theorem ofNat (limit : EnoughBytes c) (ok : checkNat c) (closed : ∀ i, Closed (σ i))
    (width : Returns c (σ 0) [] (.nat w)) (arg : Returns c (σ 1) [] (.nat x))
    (bound : Scalar.bounded x) :
    (ty.rep c).holds (Scalar.bits w x, s) (fill σ input) := by
  by_cases small : w ≤ Scalar.maxBits
  · simp only [checkNat, Id.run, pure] at ok
    split at ok <;> try contradiction
    rename_i f rf
    split at ok <;> try contradiction
    rename_i a proof ra
    have outer : Returns c (fill σ input) [] (.ctor ``BitVec.ofFin [fill σ f]) :=
      .of_gives (run_ok (ctx := c.model) closed (by simp [holds]) rf ⟨0,fun _ _ => rfl⟩)
    have inner : Returns c (fill σ f) [] (.ctor ``Fin.mk [fill σ a, fill σ proof]) :=
      .of_gives (run_ok (ctx := c.model) closed (by simp [holds]) ra ⟨0,fun _ _ => rfl⟩)
    simp only [Bool.and_eq_true] at ok
    obtain ⟨⟨⟨cf,ca⟩,ch⟩,ok⟩ := ok
    refine .inl ⟨_, _, outer, .one (by intro h; cases h) (Soundness.fill_closed closed cf), .inl ⟨_, _, inner,
      .mkFin (Soundness.fill_closed closed ca) (Soundness.fill_closed closed ch), .inl ⟨x % 2^w, ?_,
      bounded_of_le bound (Nat.mod_le ..), remainder limit small ok closed width arg bound⟩⟩⟩
    simp [Scalar.bits, small, Nat.shiftLeft_eq]
  · exact .inr ⟨`scalarLimit, ite_eq_right small⟩

end Lean.Kernel.VM.Refinement.Word
