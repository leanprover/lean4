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

/-!
Extraction shifts before reducing modulo the target width. Concatenation
does a widening shift, so its input width is absent from the arithmetic.
-/
namespace Lean.Kernel.VM.Refinement.Word.Slice
open Lean Derive Wrapper Unsigned
open Soundness (Closed Gives fill holds run_ok slots slots_closed)
open Integer.Order (cap)

def input (n : Name) : Pattern :=
  .app (.app (.app (.app (.const n 0) (.hole 0)) (.hole 1)) (.hole 2)) (.hole 3)

def neg : Pattern := .app (.app (.const ``BitVec.neg 0) (.hole 0)) (.hole 1)
def takeBits := input ``BitVec.extractLsb'
def join := input ``BitVec.append

def rounded (c : Context) (len src : Pattern) : Option Pattern := do
  let some q := Wrapper.extract c layers src | none
  let some (.op ``Nat.mod [x,m]) := Derive.run c.env c.limit [] q | none
  guard (checkPow c len m)
  return x

def checkNeg (c : Context) : Bool := Id.run do
  let some x := rounded c (.hole 0) neg | return false
  let some (.op ``Nat.sub [m,a]) := Derive.run c.env c.limit [] x | return false
  return checkPow c (.hole 0) m && readLayers c layers 1 a

def checkSlice (c : Context) : Bool := Id.run do
  let some x := rounded c (.hole 2) takeBits | return false
  let some (.op ``Nat.shiftRight [a,.hole 1]) := Derive.run c.env c.limit [] x | return false
  return readLayers c layers 3 a

def field (q a : Pattern) : Pattern := .app (.app (.const ``BitVec.toNat 0) q) a

def checkJoin (c : Context) : Bool := Id.run do
  let some (.app (.app f (.app (.app (.const ``BitVec.toNat 0) w) t)) b) :=
    Wrapper.extract c layers join | return false
  let some (.app (.app g a) (.hole 1)) := Wrapper.extract c layers t | return false
  return operation c ``Nat.lor f && operation c ``Nat.shiftLeft g &&
    readLayers c layers 1 (field (.hole 0) (.hole 1)) &&
    readLayers c layers 2 a && readLayers c layers 3 b &&
    w.bounded 0 && t.bounded 0 && a.bounded 0 && b.bounded 0

variable {c : Context} {σ : Nat → Spec.Term} {n i x y : Nat} {s : Store} {p q a : Pattern}

theorem round_ok (ok : rounded c q p = some a) (limit : EnoughBytes c)
    (cl : ∀ i, Closed (σ i)) (small : n ≤ Scalar.maxBits)
    (len : Returns c (fill σ q) [] (.nat n)) (val : Returns c (fill σ a) [] (.nat x)) :
    (ty.rep c).holds (Scalar.bits n x,s) (fill σ p) := by
  simp only [rounded] at ok
  split at ok <;> try contradiction
  rename_i src unpack
  split at ok <;> try contradiction
  rename_i b m run
  simp only [guard,Bind.bind] at ok
  split at ok <;> try contradiction
  rename_i test
  obtain rfl : b = a := Option.some.inj ok
  have fit : Scalar.bounded (x%2^n) := (bounded_iff _).2
    (Nat.lt_of_lt_of_le (Nat.mod_lt x (Nat.two_pow_pos n)) (Nat.pow_le_pow_right (by decide) small))
  have mod : Returns c (bin ``Nat.mod (fill σ b) (fill σ m)) [] (.nat (x%2^n)) :=
    .binary (op := fun a b => Spec.numeral c.limit (a%b)) rfl val
      (power limit small test cl len) (numeral_ok limit fit)
  have eq : Scalar.bits n x = .nat (x%2^n) := by simp [Scalar.bits,small,Nat.shiftLeft_eq]
  rw [eq]
  exact Wrapper.pack (P := NatRep c) (v := .nat _) (s := s) unpack cl (.inl ⟨_,rfl,fit,
    .of_gives (run_ok (ctx := c.model) cl (by simp [holds]) run mod.unapp.unapp.gives)⟩)

theorem neg_ok (ok : checkNeg c) (limit : EnoughBytes c)
    (cl : ∀ i, Closed (σ i)) (small : n ≤ Scalar.maxBits)
    (len : Returns c (σ 0) [] (.nat n)) (arg : (ty.rep c).holds (.nat x,s) (σ 1)) :
    (ty.rep c).holds (Scalar.bits n ((1 <<< n)-x),s) (fill σ neg) := by
  simp only [checkNeg,Id.run,pure] at ok
  split at ok <;> try contradiction
  rename_i src rounded
  split at ok <;> try contradiction
  rename_i m a run
  simp only [Bool.and_eq_true] at ok
  obtain ⟨_,eq,_,val⟩ := projectLayers ok.2 cl arg (by intro _ h; contradiction)
  cases eq
  have bound : 2^n-x ≤ cap := Nat.le_trans (Nat.sub_le ..) (Nat.pow_le_pow_right (by decide) small)
  have sub : Returns c (bin ``Nat.sub (fill σ m) (fill σ a)) [] (.nat (2^n-x)) :=
    .binary (op := fun a b => Spec.numeral c.limit (a-b)) rfl
      (power limit small ok.1 cl len) val (Integer.Order.numeral limit bound)
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact round_ok rounded limit cl small len (.of_gives
    (run_ok (ctx := c.model) cl (by simp [holds]) run sub.unapp.unapp.gives))

theorem slice_ok (ok : checkSlice c) (limit : EnoughBytes c)
    (cl : ∀ i, Closed (σ i)) (idx : Returns c (σ 1) [] (.nat i))
    (len : Returns c (σ 2) [] (.nat n)) (arg : (ty.rep c).holds (.nat x,s) (σ 3)) :
    (ty.rep c).holds (Scalar.bits n (x >>> i),s) (fill σ takeBits) := by
  simp only [checkSlice,Id.run,pure] at ok
  split at ok <;> try contradiction
  rename_i src rounded
  split at ok <;> try contradiction
  rename_i a run
  obtain ⟨_,eq,bnd,val⟩ := projectLayers ok cl arg (by intro _ h; contradiction)
  cases eq
  by_cases small : n ≤ Scalar.maxBits
  · have sh : Returns c (bin ``Nat.shiftRight (fill σ a) (σ 1)) [] (.nat (x >>> i)) :=
      .binary (op := fun a b => Spec.numeral c.limit (a >>> b)) rfl val idx
        (numeral_ok limit (bounded_of_le bnd (Nat.shiftRight_le ..)))
    exact round_ok rounded limit cl small len (.of_gives
      (run_ok (ctx := c.model) cl (by simp [holds]) run sh.unapp.unapp.gives))
  · exact .inr ⟨`scalarLimit,ite_eq_right small⟩

theorem join_ok (ok : checkJoin c) (limit : EnoughBytes c)
    (cl : ∀ i, Closed (σ i)) (small : n ≤ Scalar.maxBits)
    (len : Returns c (σ 1) [] (.nat n)) (lhs : (ty.rep c).holds (.nat x,s) (σ 2))
    (rhs : (ty.rep c).holds (.nat y,s) (σ 3)) :
    (ty.rep c).holds (Scalar.num ((x <<< n) ||| y),s) (fill σ join) := by
  simp only [checkJoin,Id.run,pure] at ok
  split at ok <;> try contradiction
  rename_i f w t b outer
  split at ok <;> try contradiction
  rename_i g a inner
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨op,shift⟩,read⟩,l⟩,r⟩,cw⟩,ct⟩,ca⟩,cb⟩ := ok
  obtain ⟨_,eq,bnd,vx⟩ := projectLayers l cl lhs (by intro _ h; contradiction)
  cases eq
  obtain ⟨_,eq,_,vy⟩ := projectLayers r cl rhs (by intro _ h; contradiction)
  cases eq
  unfold Scalar.num
  split
  · rename_i bound
    have fit := bounded_of_le bound Nat.left_le_or
    have sh : Returns c (bin ``Nat.shiftLeft (fill σ a) (σ 1)) [] (.nat (x <<< n)) := by
      refine Returns.binary (n := ``Nat.shiftLeft)
        (op := fun u v => if v > 0xffffffff || Spec.numBytes u + v / 8 + 1 > c.limit
          then none else Spec.numeral c.limit (u <<< v)) rfl vx len ?_
      simp only [shift_ok limit bnd small, Bool.false_eq_true, ite_false, numeral_ok limit fit]
    have left := operation_ok shift cl ca (by rfl : (Pattern.hole 1).bounded 0) sh
    have v : (ty.rep c).holds (.nat (x <<< n),s) (fill σ t) :=
      Wrapper.pack (P := NatRep c) (v := .nat _) (s := s) inner cl (.inl ⟨_,rfl,fit,left⟩)
    have closed := slots_closed (Soundness.fill_closed cl cw) (Soundness.fill_closed cl ct)
      (cl 0) (cl 0) (cl 0) (cl 0) (cl 0)
    obtain ⟨_,eq,_,ret⟩ := projectLayers read closed v (by intro _ h; contradiction)
    cases eq
    have lor : Returns c (bin ``Nat.lor (fill σ (field w t)) (fill σ b)) [] (.nat ((x <<< n) ||| y)) :=
      .binary (op := fun a b => Spec.numeral c.limit (a ||| b)) rfl ret vy (numeral_ok limit bound)
    have cf : (field w t).bounded 0 := by simp [field,Pattern.bounded,cw,ct]
    exact Wrapper.pack (P := NatRep c) (v := .nat _) (s := s) outer cl
      (.inl ⟨_,rfl,bound,operation_ok op cl cf cb lor⟩)
  · exact ty.stuck _ _ _ _

end Lean.Kernel.VM.Refinement.Word.Slice
