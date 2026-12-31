/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Word
import all Lean.Kernel.VM.Refinement.WordArithmetic
import all Lean.Kernel.VM.Refinement.Wrapper
import all Lean.Kernel.VM.Refinement.RangeRules
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

/-!
The bitvector quantifier builds its argument with `BitVec.cons`.
Check that the constructor payload is a left shift followed by a bitwise or.
-/

namespace Lean.Kernel.VM.Refinement.Word
open Lean Derive Wrapper Unsigned
open Soundness (Closed Gives fill fill_closed run_ok holds slots slots_closed)

def layers := [bv,fin]

def zero : Pattern := .app (.app (.const ``BitVec.ofNat 0) (Ranges.num 0)) (Ranges.num 0)

def cons (width bit tail : Pattern) : Pattern :=
  .app (.app (.app (.const ``BitVec.cons 0) width) bit) tail

def digit (b : Bool) : Pattern := .const (boolName b) 0

def ground (c : Context) (p : Pattern) (x : Nat) (facts : Case := []) : Bool :=
  decide ((Derive.reduce c.env c.limit facts true 128 ⟨512,[]⟩ p []).map Prod.fst = some (.num x))

def projectedPayload (c : Context) (p : Pattern) : Option Pattern := do
  let .app (.app (.const n k) w) x := p | none
  guard (w.bounded 0 && x.bounded 0 &&
    Wrapper.check c layers (.app (.app (.const n k) (.hole 0)) (.hole 4)))
  Wrapper.extract c layers x

def packed (c : Context) (p : Pattern) (k : Name) : Option (Pattern × Pattern) :=
  match projectedPayload c p with
  | some (.app (.app op x) y) =>
    if x.bounded 0 && y.bounded 0 && operation c k op then some (x,y) else none
  | _ => none

def inputCons (b : Bool) := cons (.hole 0) (digit b) (.hole 1)

def checkConsWith (c : Context) (bit : Pattern) (facts : Case) (b : Bool) : Bool := Id.run do
  let some q := Wrapper.extract c layers (cons (.hole 0) bit (.hole 1)) | return false
  let some (l,r) := packed c q ``Nat.lor | return false
  let some (u,.hole 0) := packed c l ``Nat.shiftLeft | return false
  return ground c u b.toNat facts && readLayers c layers 1 r

def checkCons (c : Context) (b : Bool) := checkConsWith c (digit b) [] b

def checkZero (c : Context) : Bool :=
  ((Wrapper.extract c layers zero).map (ground c · 0)).getD false

variable {c : Context} {σ : Nat → Spec.Term} {p q l r : Pattern} {s : Store} {n i x : Nat} {b : Bool}

theorem groundWith_ok {facts : Case} (ok : ground c p x facts) (valid : holds c.model σ facts) (cl : ∀ i, Closed (σ i)) : Returns c (fill σ p) [] (.nat x) := by
  simp only [ground,decide_eq_true_eq,Option.map_eq_some_iff] at ok
  obtain ⟨⟨_,_⟩,r,eq⟩ := ok
  cases eq
  exact .of_gives (Soundness.reduce_ok (ctx := c.model) cl valid r ⟨0,fun _ _ => rfl⟩)

theorem ground_ok (ok : ground c p x) (cl : ∀ i, Closed (σ i)) : Returns c (fill σ p) [] (.nat x) :=
  groundWith_ok ok (by simp [holds]) cl

theorem projected_ok (s : Store) (ok : projectedPayload c p = some q) (cl : ∀ i, Closed (σ i))
    (small : Scalar.bounded x) (ret : Returns c (fill σ q) [] (.nat x)) :
    Returns c (fill σ p) [] (.nat x) := by
  simp only [projectedPayload] at ok
  split at ok <;> try contradiction
  rename_i n k w y
  by_cases check : w.bounded 0 && y.bounded 0 &&
      Wrapper.check c layers (.app (.app (.const n k) (.hole 0)) (.hole 4))
  · simp only [guard,check,↓reduceIte,pure_bind] at ok
    simp only [Bool.and_eq_true] at check
    have empty : Closed .stuck := fun _ _ => rfl
    have closed := slots_closed (fill_closed cl check.1.1) empty empty empty (fill_closed cl check.1.2) empty empty
    have arg := Wrapper.pack (P := NatRep c) (v := .nat x) (s := s) ok cl (.inl ⟨x,rfl,small,ret⟩)
    have h := check_sound (P := NatRep c) (s := s) (v := .nat x) check.2 closed arg
      (fun r => nofun) (fun _ _ red hx => ScalarType.observes (ty := .nat) hx (fun _ => red _))
    rcases h with ⟨a,eq,_,h⟩ | ⟨_,eq⟩
    · change Value.nat x = .nat a at eq
      cases eq
      exact h
    · contradiction
  · simp [guard,check,failure,Option.bind] at ok

theorem packed_ok (s : Store) {name : Name} (ok : packed c p name = some (l,r)) (cl : ∀ i, Closed (σ i))
    (small : Scalar.bounded x) (ret : Returns c (bin name (fill σ l) (fill σ r)) [] (.nat x)) :
    Returns c (fill σ p) [] (.nat x) := by
  unfold packed at ok
  split at ok <;> try contradiction
  rename_i op a b view
  split at ok <;> try contradiction
  rename_i check
  cases ok
  simp only [Bool.and_eq_true] at check
  exact projected_ok s view cl small (operation_ok check.2 cl check.1.1 check.1.2 ret)

theorem zero_ok (ok : checkZero c) (cl : ∀ i, Closed (σ i)) :
    (ty.rep c).holds (.nat 0,s) (fill σ zero) := by
  simp only [checkZero] at ok
  cases ex : Wrapper.extract c layers zero with
  | none => simp [ex] at ok
  | some q =>
    simp [ex] at ok
    exact Wrapper.pack (P := NatRep c) (v := .nat 0) (s := s) ex cl
      (.inl ⟨0,rfl,by decide,ground_ok ok cl⟩)

def prepend (n : Nat) (b : Bool) (x : Nat) := (b.toNat <<< n) ||| x

theorem consWith_ok {bit : Pattern} {facts : Case}
    (ok : checkConsWith c bit facts b) (valid : holds c.model σ facts)
    (cl : ∀ i, Closed (σ i)) (limit : EnoughBytes c)
    (bound : n < Scalar.maxBits) (width : Returns c (σ 0) [] (.nat n))
    (tail : (ty.rep c).holds (.nat i,s) (σ 1)) :
    (ty.rep c).holds (.nat (prepend n b i),s) (fill σ (cons (.hole 0) bit (.hole 1))) := by
  simp only [checkConsWith,Id.run,pure] at ok
  split at ok <;> try contradiction
  rename_i q unpack
  split at ok <;> try contradiction
  rename_i l r join
  split at ok <;> try contradiction
  rename_i u shift
  simp only [Bool.and_eq_true] at ok
  obtain ⟨a,eq,ha,ret⟩ := projectLayers ok.2 cl tail (fun _ => nofun)
  cases eq
  have fit : Scalar.bounded (b.toNat <<< n) := by
    rw [bounded_iff, Nat.shiftLeft_eq]
    cases b
    · simp [Nat.two_pow_pos]
    · simpa using Nat.pow_lt_pow_of_lt (by decide : 1 < 2) bound
  have high : Returns c (fill σ l) [] (.nat (b.toNat <<< n)) := by
    refine packed_ok s shift cl fit ?_
    have small : Scalar.bounded b.toNat := by cases b <;> decide
    refine Returns.binary (n := ``Nat.shiftLeft)
      (op := fun x y => if y > 0xffffffff || Spec.numBytes x + y / 8 + 1 > c.limit
        then none else Spec.numeral c.limit (x <<< y)) rfl (groundWith_ok ok.1 valid cl) width ?_
    simp only [shift_ok limit small (Nat.le_of_lt bound), Bool.false_eq_true, ite_false, numeral_ok limit fit]
  have both := Plain.bound .lor fit ha
  have z : Returns c (fill σ q) [] (.nat (prepend n b i)) :=
    packed_ok s join cl both (.binary (op := fun x y => Spec.numeral c.limit (x ||| y))
      rfl high ret (numeral_ok limit both))
  exact Wrapper.pack (P := NatRep c) (v := .nat _) (s := s) unpack cl (.inl ⟨_,rfl,both,z⟩)

theorem cons_ok (ok : checkCons c b) (cl : ∀ i, Closed (σ i)) (limit : EnoughBytes c)
    (bound : n < Scalar.maxBits) (width : Returns c (σ 0) [] (.nat n))
    (tail : (ty.rep c).holds (.nat i,s) (σ 1)) :
    (ty.rep c).holds (.nat (prepend n b i),s) (fill σ (inputCons b)) :=
  consWith_ok ok (by simp [holds]) cl limit bound width tail

end Lean.Kernel.VM.Refinement.Word
