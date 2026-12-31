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
import all Lean.Kernel.VM.Refinement.Word
import all Lean.Kernel.VM.Refinement.WordArithmetic
import all Lean.Kernel.VM.Refinement.Modular
import all Lean.Kernel.VM.Refinement.Wrapper
import all Lean.Kernel.VM.Refinement.Strict
import all Lean.Kernel.VM.Refinement.Ternary
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Refinement.IntegerArithmetic
import all Lean.Kernel.VM.Refinement.OrderProofs
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

/-!
Logical shifts use a natural shift count. Left shift computes an intermediate
natural number before taking the remainder, including when the count exceeds
the width. The VM may skip the shift in that case after checking its bound.
-/

namespace Lean.Kernel.VM.Refinement.Word.Shift
open Lean Derive Wrapper Unsigned
open Soundness (Closed Gives fill holds run_ok)
open Integer.Order (cap)

def left : Value → Value → Value → Value
  | .nat w,.nat x,.nat i =>
    if w ≤ Scalar.maxBits then
      if i > Scalar.maxBits then .stuck `scalarLimit else if i ≥ w then .nat 0 else Scalar.bits w (x <<< i)
    else .stuck `scalarLimit
  | _,_,_ => .stuck `expectedNat

def right : Value → Value → Value
  | .nat x,.nat i => .nat (x >>> i)
  | _,_ => .stuck `expectedNat

def invert : Value → Value → Value
  | .nat w,.nat x =>
    if w ≤ Scalar.maxBits then .nat (((1 <<< w)-1) ^^^ x) else .stuck `scalarLimit
  | _,_ => .stuck `expectedNat

def checkLeft (c : Context) (width p : Pattern) : Bool := Id.run do
  let some q := Wrapper.extract c layers p | return false
  let some (.op ``Nat.mod [.app (.app f a) (.hole 1),n]) := Derive.run c.env c.limit [] q | return false
  return checkPow c width n && a.bounded 0 && operation c ``Nat.shiftLeft f && readLayers c layers 0 a

def checkRight (c : Context) (p : Pattern) : Bool := Id.run do
  let some q := Wrapper.extract c layers p | return false
  let some (.op ``Nat.shiftRight [a,.hole 1]) := Derive.run c.env c.limit [] q | return false
  return readLayers c layers 0 a

def checkInvert (c : Context) (width p : Pattern) : Bool := Id.run do
  let some (.app (.app f a) b) := Wrapper.extract c layers p | return false
  let some (.op ``Nat.sub [n,k]) := Derive.run c.env c.limit [] a | return false
  return a.bounded 0 && b.bounded 0 && operation c ``Nat.xor f &&
    readLayers c layers 0 b && checkPow c width n && decide (Derive.run c.env c.limit [] k = some (.num 1))

variable {c : Context} {σ : Nat → Spec.Term} {p width : Pattern}
  {v u : Value} {s t : Store} {n i : Nat}

theorem left_ok (ok : checkLeft c width p) (limit : EnoughBytes c) (cl : ∀ i, Closed (σ i))
    (hw : Returns c (fill σ width) [] (.nat n))
    (hv : (ty.rep c).holds (v,s) (σ 0)) (live : ∀ e, v ≠ .stuck e)
    (hi : Returns c (σ 1) [] (.nat i)) :
    (ty.rep c).holds (left (.nat n) v (.nat i),t) (fill σ p) := by
  simp only [checkLeft, Id.run, pure] at ok
  split at ok <;> try contradiction
  rename_i q unpack
  split at ok <;> try contradiction
  rename_i f a m run
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨pow,ca⟩,op⟩,read⟩ := ok
  obtain ⟨x,rfl,small,hx⟩ := projectLayers read cl hv live
  by_cases capN : n ≤ Scalar.maxBits
  · by_cases capI : i > Scalar.maxBits
    · exact .inr ⟨`scalarLimit,by rw [left,ite_eq_left capN,ite_eq_left capI]⟩
    have le := Nat.le_of_not_gt capI
    have large : x <<< i ≤ cap * cap := by
      rw [Nat.shiftLeft_eq]
      exact Nat.mul_le_mul (Nat.le_of_lt ((bounded_iff _).mp small)) (Nat.pow_le_pow_right (by decide) le)
    have sh : Returns c (bin ``Nat.shiftLeft (fill σ a) (σ 1)) [] (.nat (x <<< i)) := by
      refine Returns.binary (n := ``Nat.shiftLeft)
        (op := fun u v => if v > 0xffffffff || Spec.numBytes u + v / 8 + 1 > c.limit
          then none else Spec.numeral c.limit (u <<< v)) rfl hx hi ?_
      simp only [shift_ok limit small le, Bool.false_eq_true, ite_false, Integer.Arithmetic.fits limit large]
    have mid : Returns c (fill σ (.app (.app f a) (.hole 1))) [] (.nat (x <<< i)) :=
      operation_ok op cl ca (by rfl : (Pattern.hole 1).bounded 0) sh
    have fit : Scalar.bounded ((x <<< i) % 2^n) :=
      (bounded_iff _).mpr (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos n))
        (Nat.pow_le_pow_right (by decide) capN))
    have mod : Returns c (bin ``Nat.mod (fill σ (.app (.app f a) (.hole 1))) (fill σ m))
        [] (.nat ((x <<< i) % 2^n)) :=
      .binary (op := fun a b => Spec.numeral c.limit (a%b)) rfl mid (power limit capN pow cl hw)
        (numeral_ok limit fit)
    have eq : left (.nat n) (.nat x) (.nat i) = .nat ((x <<< i) % 2^n) := by
      rw [left,ite_eq_left capN,ite_eq_right capI]
      split
      · rename_i h
        rw [Nat.shiftLeft_eq,Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 h) x)]
      · simp [Scalar.bits,capN,Nat.shiftLeft_eq]
    rw [eq]
    exact Wrapper.pack (P := NatRep c) (v := .nat _) (s := t) unpack cl (.inl ⟨_,rfl,fit,
      .of_gives (run_ok (ctx := c.model) cl (by simp [holds]) run mod.unapp.unapp.gives)⟩)
  · exact .inr ⟨`scalarLimit,by rw [left,ite_eq_right capN]⟩

theorem right_ok (ok : checkRight c p) (limit : EnoughBytes c) (cl : ∀ i, Closed (σ i))
    (hv : (ty.rep c).holds (v,s) (σ 0)) (live : ∀ e, v ≠ .stuck e)
    (hi : Returns c (σ 1) [] (.nat i)) :
    (ty.rep c).holds (right v (.nat i),t) (fill σ p) := by
  simp only [checkRight, Id.run, pure] at ok
  split at ok <;> try contradiction
  rename_i q unpack
  split at ok <;> try contradiction
  rename_i a run
  obtain ⟨x,rfl,small,hx⟩ := projectLayers ok cl hv live
  have fit := bounded_of_le small (Nat.shiftRight_le x i)
  have sh : Returns c (bin ``Nat.shiftRight (fill σ a) (σ 1)) [] (.nat (x >>> i)) :=
    .binary (op := fun a b => Spec.numeral c.limit (a >>> b)) rfl hx hi (numeral_ok limit fit)
  exact Wrapper.pack (P := NatRep c) (v := .nat _) (s := t) unpack cl (.inl ⟨_,rfl,fit,
    .of_gives (run_ok (ctx := c.model) cl (by simp [holds]) run sh.unapp.unapp.gives)⟩)

theorem invert_ok (ok : checkInvert c width p) (limit : EnoughBytes c) (cl : ∀ i, Closed (σ i))
    (hw : Returns c (fill σ width) [] (.nat n))
    (hv : (ty.rep c).holds (v,s) (σ 0)) (live : ∀ e, v ≠ .stuck e) :
    (ty.rep c).holds (invert (.nat n) v,s) (fill σ p) := by
  simp only [checkInvert, Id.run, pure] at ok
  split at ok <;> try contradiction
  rename_i f a b unpack
  split at ok <;> try contradiction
  rename_i m k run
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨ca,cb⟩,op⟩,read⟩,pow⟩,one⟩ := ok
  obtain ⟨x,rfl,small,hx⟩ := projectLayers read cl hv live
  by_cases capN : n ≤ Scalar.maxBits
  · have fit : Scalar.bounded (2^n-1) := by
      rw [bounded_iff]
      have h := Nat.two_pow_pos n
      apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) capN)
      omega
    have oneNat : Returns c (fill σ k) [] (.nat 1) :=
      .of_gives (run_ok (ctx := c.model) cl (by simp [holds]) one ⟨0,fun _ _ => rfl⟩)
    have sub : Returns c (bin ``Nat.sub (fill σ m) (fill σ k)) [] (.nat (2^n-1)) :=
      .binary (op := fun a b => Spec.numeral c.limit (a-b)) rfl (power limit capN pow cl hw)
        oneNat (numeral_ok limit fit)
    have mask : Returns c (fill σ a) [] (.nat (2^n-1)) :=
      .of_gives (run_ok (ctx := c.model) cl (by simp [holds]) run sub.unapp.unapp.gives)
    have out := Plain.bound .xor fit small
    have xor : Returns c (bin ``Nat.xor (fill σ a) (fill σ b)) [] (.nat ((2^n-1) ^^^ x)) :=
      .binary (op := fun a b => Spec.numeral c.limit (a ^^^ b)) rfl mask hx (numeral_ok limit out)
    rw [invert,ite_eq_left capN,Nat.shiftLeft_eq,Nat.one_mul]
    exact Wrapper.pack (P := NatRep c) (v := .nat _) (s := s) unpack cl (.inl ⟨_,rfl,out,
      operation_ok op cl ca cb xor⟩)
  · exact .inr ⟨`scalarLimit,by rw [invert,ite_eq_right capN]⟩


theorem shifted {op : Value → Value → Value}
    (hv : (ty.rep c).holds (v,s) (σ 0)) (hu : (NatRep c).holds (u,t) (σ 1))
    (ok : ∀ i, (∀ e, v ≠ .stuck e) → Returns c (σ 1) [] (.nat i) →
      (ty.rep c).holds (op v (.nat i),t) (fill σ p)) :
    (ty.rep c).holds (binaryResult op v u,t) (fill σ p) := by
  by_cases dead : ∃ e, v = .stuck e
  · obtain ⟨_,rfl⟩ := dead
    exact ty.stuck _ _ _ _
  rcases hu with ⟨i,eq,_,hi⟩ | ⟨why,eq⟩
  · change u = .nat i at eq
    subst u
    have same : binaryResult op v (.nat i) = op v (.nat i) := by
      cases v <;> try rfl
      exact False.elim (dead ⟨_,rfl⟩)
    rw [same]
    exact ok i (fun r h => dead ⟨r,h⟩) hi
  · change u = .stuck why at eq
    subst u
    cases v <;> exact ty.stuck _ _ _ _

variable {pr : Program} {Γ : List Slot} {id : Nat} {x y z : Code} {f w a b : Expr}

def Source (e w a b : Expr) (width p : Pattern) :=
  ∀ ρ : Locals, ∃ σ, (∀ i, Closed (σ i)) ∧ σ 0 = ρ.read a ∧ σ 1 = ρ.read b ∧
    fill σ width = ρ.read w ∧ ρ.read e = fill σ p

theorem leftCodeAt (src : Source (.app (.app f a) b) w a b width p) (ok : checkLeft c width p) (link : StrictLink pr id left)
    (len : NatCode c pr Γ x w .nat) (lhs : NatCode c pr Γ y a ty) (rhs : NatCode c pr Γ z b .nat) :
    NatCode c pr Γ (.call id #[x,y,z]) (.app (.app f a) b) ty := by
  apply NatCode.ofSucc
  intro env ρ limit bindings fuel s valid
  refine Realizes.strictTernary valid link
    (fun _ h => Realizes.demandOfEval (ty := .nat) h (len.ready limit bindings))
    (fun _ h => Realizes.demandOfEval (ty := ty) h (lhs.ready limit bindings))
    (fun _ h => Realizes.demandOfEval (ty := .nat) h (rhs.ready limit bindings)) ?_
  intro t v u s₀ s₁ s₂ ht hv hu
  rcases ht with ⟨n, ht, _, hw⟩ | ⟨why,ht⟩
  · change t = .nat n at ht
    subst t
    obtain ⟨σ,cl,ha,hb,hw',he⟩ := src ρ
    rw [← ha] at hv
    rw [← hb] at hu
    rw [he]
    exact shifted hv hu fun _ live hi => left_ok ok limit cl (hw'.symm ▸ hw) hv live hi
  · change t = .stuck why at ht
    subst t
    exact ty.stuck _ _ _ _

theorem rightCodeAt (src : InstanceOf (.app (.app f a) b) a b p)
    (ok : checkRight c p) (link : TernaryLink pr id right)
    (lhs : NatCode c pr Γ x a ty) (rhs : NatCode c pr Γ y b .nat) :
    NatCode c pr Γ (.call id #[.erased,x,y]) (.app (.app f a) b) ty := by
  apply NatCode.ofSucc
  intro env ρ limit bindings fuel s valid
  refine Realizes.typeBinary valid link
    (fun _ h => Realizes.demandOfEval (ty := ty) h (lhs.ready limit bindings))
    (fun _ h => Realizes.demandOfEval (ty := .nat) h (rhs.ready limit bindings)) ?_
  intro v u s₁ s₂ hv hu
  obtain ⟨σ,cl,ha,hb,he⟩ := src ρ
  rw [← ha] at hv
  rw [← hb] at hu
  rw [he]
  exact shifted hv hu fun _ live hi => right_ok ok limit cl hv live hi

theorem invertCodeAt (src : Source (.app f a) w a a width p) (ok : checkInvert c width p)
    (bound : id < pr.decls.size) (impl : Implements pr.decls[id]!.op (.binary invert))
    (len : NatCode c pr Γ x w .nat) (arg : NatCode c pr Γ y a ty) :
    NatCode c pr Γ (.call id #[x,y]) (.app f a) ty := by
  apply NatCode.ofSucc
  intro env ρ limit bindings fuel s valid
  refine Realizes.binaryPrim valid bound impl
    (fun _ h => Realizes.demandOfEval (ty := .nat) h (len.ready limit bindings))
    (fun _ h => Realizes.demandOfEval (ty := ty) h (arg.ready limit bindings)) ?_
  intro u v s₁ s₂ hu hv
  rcases hu with ⟨n, eq, _, hw⟩ | ⟨why,eq⟩
  · change u = .nat n at eq
    subst u
    by_cases dead : ∃ e, v = .stuck e
    · obtain ⟨_,rfl⟩ := dead
      exact ty.stuck _ _ _ _
    have same : binaryResult invert (.nat n) v = invert (.nat n) v := by
      cases v <;> try rfl
      exact False.elim (dead ⟨_,rfl⟩)
    rw [same]
    obtain ⟨σ,cl,ha,_,hw',he⟩ := src ρ
    rw [← ha] at hv
    rw [he]
    exact invert_ok ok limit cl (hw'.symm ▸ hw) hv (fun r h => dead ⟨r,h⟩)
  · change u = .stuck why at eq
    subst u
    exact ty.stuck _ _ _ _

theorem leftCode (ok : checkLeft c (operator 0 w) (operands f)) (link : StrictLink pr id left)
    (len : NatCode c pr Γ x w .nat) (lhs : NatCode c pr Γ y a ty) (rhs : NatCode c pr Γ z b .nat) :
    NatCode c pr Γ (.call id #[x,y,z]) (.app (.app f a) b) ty :=
  leftCodeAt (fun ρ => ⟨_,holeValues_closed ρ a b,rfl,rfl,operator_fill ρ _ _ _ _,by
    simp only [operands,fill,operator_fill]; rfl⟩) ok link len lhs rhs

theorem rightCode (ok : checkRight c (operands f)) (link : TernaryLink pr id right)
    (lhs : NatCode c pr Γ x a ty) (rhs : NatCode c pr Γ y b .nat) :
    NatCode c pr Γ (.call id #[.erased,x,y]) (.app (.app f a) b) ty :=
  rightCodeAt (fun ρ => ⟨_,holeValues_closed ρ a b,rfl,rfl,by
    simp only [operands,fill,operator_fill]; rfl⟩) ok link lhs rhs

theorem invertCode (ok : checkInvert c (operator 0 w) (.app (operator 0 f) (.hole 0)))
    (bound : id < pr.decls.size) (impl : Implements pr.decls[id]!.op (.binary invert))
    (len : NatCode c pr Γ x w .nat) (arg : NatCode c pr Γ y a ty) :
    NatCode c pr Γ (.call id #[x,y]) (.app f a) ty :=
  invertCodeAt (fun ρ => ⟨_,holeValues_closed ρ a a,rfl,rfl,operator_fill ρ _ _ _ _,by
    simp only [fill,operator_fill]; rfl⟩) ok bound impl len arg

end Lean.Kernel.VM.Refinement.Word.Shift
