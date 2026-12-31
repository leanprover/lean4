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
import all Lean.Kernel.VM.Refinement.Word
import all Lean.Kernel.VM.Refinement.WordArithmetic
import all Lean.Kernel.VM.Refinement.Wrapper
import all Lean.Kernel.VM.Refinement.Strict
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Refinement.OrderProofs
import all Lean.Kernel.VM.Refinement.Modular

import all Lean.Kernel.VM.Refinement.Order

/-!
Validate bit tests by reducing each Boolean branch using the observations
on Nat.beq and Nat.ble. Only getMsbD and msb test the index against the width.
-/
namespace Lean.Kernel.VM.Refinement.Word.BitTest
open Lean Derive Wrapper Unsigned
open Soundness (Closed Gives fill holds slots slots_closed)
open Integer.Order (view view_ok succ)

variable {c : Context} {σ : Nat → Spec.Term} {i x w : Nat} {s : Store}
  {p q a b : Pattern} {facts : Case} {lhs rhs : Pattern → Bool}

def observe (n : Name) (a b : Pattern) (v : Bool) (facts : Case) : Case :=
  ⟨.op n [a,b],boolName v,[]⟩ :: facts

theorem observed {n : Name} {v : Bool} (prior : holds c.model σ facts)
    (test : Returns c (bin n (fill σ a) (fill σ b)) [] (boolHead v)) :
    holds c.model σ (observe n a b v facts) := by
  intro item h
  rcases List.mem_cons.mp h with rfl | rest
  · exact ⟨_,test.unapp.unapp.gives,fun _ => rfl⟩
  · exact prior item rest

def bit (c : Context) (facts : Case) (p : Pattern) (lhs rhs : Pattern → Bool) : Bool := Id.run do
  let some (.test ``Nat.beq [.app (.app f one) shifted,zero]) := view c facts p | return false
  let some (.op ``Nat.shiftRight [x,i]) := view c [] shifted | return false
  let masked := Pattern.app (.app f one) shifted
  return lhs x && rhs i && operation c ``Nat.land f && one.bounded 0 && shifted.bounded 0 &&
    decide (view c [] one = some (.num 1)) && decide (view c [] zero = some (.num 0)) &&
    decide (view c (observe ``Nat.beq masked zero false facts) p = some (.ctor ``Bool.true [])) &&
    decide (view c (observe ``Nat.beq masked zero true facts) p = some (.ctor ``Bool.false []))

def Reads (c : Context) (σ : Nat → Spec.Term) (arg : Pattern → Bool) (x : Nat) : Prop :=
  ∀ {p}, arg p → Scalar.bounded x ∧ Returns c (fill σ p) [] (.nat x)

theorem bit_ok (ok : bit c facts p lhs rhs) (limit : EnoughBytes c)
    (cl : ∀ i, Closed (σ i)) (prior : holds c.model σ facts)
    (val : Reads c σ lhs x) (idx : Reads c σ rhs i) :
    Returns c (fill σ p) [] (boolHead (x.testBit i)) := by
  simp only [bit, Id.run, pure] at ok
  split at ok <;> try contradiction
  rename_i f one shifted zero _
  split at ok <;> try contradiction
  rename_i a b run
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,op⟩,c1⟩,cs⟩,o⟩,z⟩,yes⟩,no⟩ := ok
  obtain ⟨fit,hx⟩ := val ha
  have bound := bounded_of_le fit (Nat.shiftRight_le x i)
  have sh : Returns c (bin ``Nat.shiftRight (fill σ a) (fill σ b)) [] (.nat (x >>> i)) :=
    .binary (op := fun u v => Spec.numeral c.limit (u >>> v)) rfl hx (idx hb).2 (numeral_ok limit bound)
  have mask : Returns c (bin ``Nat.land (fill σ one) (fill σ shifted)) [] (.nat (1 &&& (x >>> i))) :=
    .binary (op := fun u v => Spec.numeral c.limit (u &&& v)) rfl
      (view_ok cl (by simp [holds]) o ⟨0,fun _ _ => rfl⟩)
      (view_ok cl (by simp [holds]) run sh.unapp.unapp.gives)
      (numeral_ok limit (bounded_of_le bound Nat.and_le_right))
  let masked := Pattern.app (.app f one) shifted
  have eq : Returns c (bin ``Nat.beq (fill σ masked) (fill σ zero)) []
      (boolHead ((1 &&& (x >>> i)) == 0)) :=
    .binary (op := fun u v => Spec.bool (u == v)) rfl (operation_ok op cl c1 cs mask)
      (view_ok cl (by simp [holds]) z ⟨0,fun _ _ => rfl⟩) rfl
  change Returns c _ [] (boolHead (!((1 &&& (x >>> i)) == 0)))
  cases h : ((1 &&& (x >>> i)) == 0) <;> rw [h] at eq
  · exact view_ok cl (observed prior eq) yes ⟨0,fun _ _ => rfl⟩
  · exact view_ok cl (observed prior eq) no ⟨0,fun _ _ => rfl⟩

def flipped (c : Context) (idx : Pattern → Bool) (p : Pattern) : Bool := Id.run do
  let some (.op ``Nat.sub [q,i]) := view c [] p | return false
  let some (.op ``Nat.sub [.hole 0,one]) := view c [] q | return false
  return idx i && decide (view c [] one = some (.num 1))

theorem flipped_ok (limit : EnoughBytes c) (cl : ∀ i, Closed (σ i)) (fit : Scalar.bounded w)
    (len : Returns c (σ 0) [] (.nat w)) (idx : Reads c σ rhs i) :
    Reads c σ (flipped c rhs) (w-1-i) := by
  intro p ok
  simp only [flipped, Id.run, pure] at ok
  split at ok <;> try contradiction
  rename_i q b outer
  split at ok <;> try contradiction
  rename_i one inner
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  have small := bounded_of_le fit (Nat.sub_le w 1)
  have fit' := bounded_of_le small (Nat.sub_le (w-1) i)
  have first : Returns c (bin ``Nat.sub (σ 0) (fill σ one)) [] (.nat (w-1)) :=
    .binary (op := fun u v => Spec.numeral c.limit (u-v)) rfl len
      (view_ok cl (by simp [holds]) ok.2 ⟨0,fun _ _ => rfl⟩) (numeral_ok limit small)
  have second : Returns c (bin ``Nat.sub (fill σ q) (fill σ b)) [] (.nat (w-1-i)) :=
    .binary (op := fun u v => Spec.numeral c.limit (u-v)) rfl
      (view_ok cl (by simp [holds]) inner first.unapp.unapp.gives) (idx ok.1).2 (numeral_ok limit fit')
  exact ⟨fit',view_ok cl (by simp [holds]) outer second.unapp.unapp.gives⟩

def payload (c : Context) := readLayers c layers 1

def guarded (c : Context) (p : Pattern) (idx : Pattern → Bool) : Bool := Id.run do
  let some (.test ``Nat.ble [.app (.const ``Nat.succ 0) i,.hole 0]) := view c [] p | return false
  let facts := fun b => observe ``Nat.ble (.app (.const ``Nat.succ 0) i) (.hole 0) b []
  return idx i && decide (view c (facts false) p = some (.ctor ``Bool.false [])) &&
    bit c (facts true) p (payload c) (flipped c idx)

theorem guarded_ok (ok : guarded c p rhs) (limit : EnoughBytes c)
    (cl : ∀ i, Closed (σ i)) (fit : Scalar.bounded w) (len : Returns c (σ 0) [] (.nat w))
    (arg : Reads c σ (payload c) x) (idx : Reads c σ rhs i) :
    Returns c (fill σ p) [] (boolHead (i < w && x.testBit (w-1-i))) := by
  simp only [guarded, Id.run, pure] at ok
  split at ok <;> try contradiction
  rename_i a _
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨bound,index⟩ := idx ok.1.1
  have cmp : Returns c (bin ``Nat.ble (fill σ (.app (.const ``Nat.succ 0) a)) (fill σ (.hole 0)))
      [] (boolHead (i < w)) :=
    .binary (op := fun u v => Spec.bool (u ≤ v)) rfl (succ limit index ((bounded_iff _).1 bound)) len rfl
  cases h : decide (i < w) <;> rw [h] at cmp
  · exact view_ok cl (observed (by simp [holds]) cmp) ok.1.2 ⟨0,fun _ _ => rfl⟩
  · exact bit_ok ok.2 limit cl (observed (by simp [holds]) cmp) arg (flipped_ok limit cl fit len idx)

def slot (i : Nat) (p : Pattern) := decide (p = .hole i)
def zero (c : Context) (p : Pattern) := decide (view c [] p = some (.num 0))
def idxTy (finIdx : Bool) : ScalarType := if finIdx then .wrap fin .nat else .nat
def index (c : Context) (finIdx : Bool) : Pattern → Bool :=
  if finIdx then readLayers c [fin] 2 else slot 2

def pair (n : Name) : Pattern := .app (.app (.const n 0) (.hole 0)) (.hole 1)
def input (n : Name) : Pattern := .app (pair n) (.hole 2)
def sign (c : Context) := guarded c (pair ``BitVec.msb) (zero c)
def test (c : Context) := bit c [] (pair ``Nat.testBit) (slot 0) (slot 1)
def low (finIdx : Bool) := if finIdx then ``BitVec.getLsb else ``BitVec.getLsbD
def high (finIdx : Bool) := if finIdx then ``BitVec.getMsb else ``BitVec.getMsbD
def checkLow (c : Context) (finIdx : Bool) :=
  bit c [] (input (low finIdx)) (payload c) (index c finIdx)
def checkHigh (c : Context) (finIdx : Bool) :=
  if finIdx then bit c [] (input (high true)) (payload c) (flipped c (index c true))
  else guarded c (input (high false)) (index c false)

theorem readSlot {j : Nat} (fit : Scalar.bounded x) (h : Returns c (σ j) [] (.nat x)) :
    Reads c σ (slot j) x := by
  intro p same
  obtain rfl := of_decide_eq_true same
  exact ⟨fit,h⟩

theorem readZero (cl : ∀ i, Closed (σ i)) : Reads c σ (zero c) 0 :=
  fun {_} ok => ⟨by decide,view_ok cl (by simp [holds]) (of_decide_eq_true ok) ⟨0,fun _ _ => rfl⟩⟩

theorem readWord (cl : ∀ i, Closed (σ i)) (data : (ty.rep c).holds (.nat x,s) (σ 1)) :
    Reads c σ (payload c) x := by
  intro _ ok
  obtain ⟨_,eq,rest⟩ := projectLayers ok cl data (by intro _ h; contradiction)
  cases eq
  exact rest

theorem readIndex {f : Bool} (cl : ∀ i, Closed (σ i))
    (data : ((idxTy f).rep c).holds (.nat i,s) (σ 2)) : Reads c σ (index c f) i := by
  cases f
  · rcases data with ⟨_,eq,fit,val⟩ | ⟨_,eq⟩
    · cases eq
      exact readSlot fit val
    · cases eq
  · intro _ ok
    obtain ⟨_,eq,rest⟩ := projectLayers ok cl data (by intro _ h; contradiction)
    cases eq
    exact rest

def get (f : Bool) (w x i : Nat) := (f || i < w) && x.testBit (w-1-i)

theorem high_ok {f : Bool} (ok : checkHigh c f) (limit : EnoughBytes c)
    (cl : ∀ i, Closed (σ i)) (fit : Scalar.bounded w) (len : Returns c (σ 0) [] (.nat w))
    (data : (ty.rep c).holds (.nat x,s) (σ 1)) (idx : ((idxTy f).rep c).holds (.nat i,s) (σ 2)) :
    Returns c (fill σ (input (high f))) [] (boolHead (get f w x i)) := by
  cases f
  · exact guarded_ok ok limit cl fit len (readWord cl data) (readIndex cl idx)
  · exact bit_ok ok limit cl (by simp [holds]) (readWord cl data) (flipped_ok limit cl fit len (readIndex cl idx))

end Lean.Kernel.VM.Refinement.Word.BitTest
