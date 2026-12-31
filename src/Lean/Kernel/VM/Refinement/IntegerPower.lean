/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import Init.Data.Int.DivMod.Lemmas
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCtor
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.Integer
import all Lean.Kernel.VM.Refinement.IntegerNeg
import all Lean.Kernel.VM.Refinement.Decision
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

import all Lean.Kernel.VM.Refinement.IntegerEq

import all Lean.Kernel.VM.Refinement.Order

import all Lean.Kernel.VM.Refinement.OrderProofs

import all Lean.Kernel.VM.Refinement.IntegerArithmetic

/-! Validate the sign and parity cases in the definition of integer powers. -/

namespace Lean.Kernel.VM.Refinement.Integer.Power
open Lean Derive Order Arithmetic
open Soundness (Closed Gives fill holds slots slots_closed)

def signCase (neg : Bool) : Case := [⟨.call 0 [],ctor neg,[.hole 2]⟩]

def args (c : Context) (facts : Case) (neg : Bool) (x y : Pattern) :=
  decide (view c facts x = some (if neg then .op ``Nat.succ [.hole 2] else .call 2 [])) &&
  decide (view c facts y = some (Head.call 1 []))

def positive (c : Context) (facts : Case) (neg : Bool) (p : Pattern) :=
  match view c facts p with
  | some (.ctor ``Int.ofNat [w]) =>
    w.bounded 0 && match view c facts w with
      | some (.op ``Nat.pow [x,y]) => args c facts neg x y
      | _ => false
  | _ => false

def negative (c : Context) (facts : Case) (p : Pattern) :=
  match view c facts p with
  | some (.test ``Nat.pow [x,y]) =>
    let odd : Case := ⟨.op ``Nat.pow [x,y],``Nat.succ,[.hole 4]⟩ :: facts
    args c facts true x y && match view c odd p with
      | some (.ctor ``Int.negSucc [w]) =>
        w.bounded 0 && decide (view c odd w = some (Head.call 4 []))
      | _ => false
  | _ => false

def parity (c : Context) (a b : Pattern) :=
  match view c (signCase true) a with
  | some (.op ``Nat.mod [x,y]) =>
    decide (view c (signCase true) x = some (Head.call 1 [])) &&
    decide (view c (signCase true) y = some (Head.num 2)) &&
    decide (view c (signCase true) b = some (Head.num 0))
  | _ => false

def validate (c : Context) (f : Expr) :=
  let p := expr f
  positive c (signCase false) false p &&
  match view c (signCase true) p with
  | some (.test ``Nat.beq [a,b]) =>
    let q := Head.op ``Nat.beq [a,b]
    parity c a b &&
    positive c (⟨q,``Bool.true,[]⟩ :: signCase true) true p &&
    negative c (⟨q,``Bool.false,[]⟩ :: signCase true) p
  | _ => false

variable {c : Context} {σ : Nat → Spec.Term} {facts : Case} {p a b : Pattern}
  {i : Int} {n : Nat}

structure Inputs (c : Context) (σ : Nat → Spec.Term) (i : Int) (n : Nat) : Prop where
  limit : EnoughBytes c
  closed : ∀ j, Closed (σ j)
  base : Scalar.bounded i.natAbs
  exponent : Scalar.bounded n
  ok : Scalar.powOK i.natAbs n
  field : Returns c (σ 2) [] (.nat (intField i))
  arg : Returns c (σ 1) [] (.nat n)

theorem power (inp : Inputs c σ i n) (ok : holds c.model σ facts)
    (test : args c facts (sign i) a b) :
    Gives (Soundness.job c.model σ (.op ``Nat.pow [a,b])) (.nat (i.natAbs ^ n)) := by
  simp only [args,Bool.and_eq_true,decide_eq_true_eq] at test
  have x : Returns c (fill σ a) [] (.nat i.natAbs) := by
    cases i with
    | ofNat m => exact view_ok inp.closed ok test.1 inp.field.gives
    | negSucc m =>
      exact view_ok inp.closed ok test.1 (inp.field.succ inp.limit inp.base).unapp.gives
  have y := view_ok inp.closed ok test.2 inp.arg.gives
  have r : Returns c (bin ``Nat.pow (fill σ a) (fill σ b)) [] (.nat (i.natAbs ^ n)) := by
    refine Returns.binary (op := fun x y =>
      if y > 0xffffffff || (x > 1 && Spec.numBytes x * y > c.limit)
      then none else Spec.numeral c.limit (x ^ y)) rfl x y ?_
    simp only [pow_ok inp.limit inp.ok, Bool.false_eq_true, ite_false,
      numeral_ok inp.limit (pow_bounded inp.ok)]
  exact r.unapp.unapp.gives

theorem positive_ok (inp : Inputs c σ i n) (ok : holds c.model σ facts)
    (test : positive c facts (sign i) p) :
    Output c (fill σ p) (.ofNat (i.natAbs ^ n)) := by
  unfold positive at test
  split at test <;> try contradiction
  rename_i w eq
  obtain ⟨bound,test⟩ := Bool.and_eq_true _ _ |>.mp test
  split at test <;> try contradiction
  rename_i a b pow
  exact ⟨fill σ w,Soundness.fill_closed inp.closed bound,
    view_ok inp.closed ok eq ⟨0,fun _ _ => rfl⟩,
    view_ok inp.closed ok pow (power inp ok test)⟩

theorem parity_ok (inp : Inputs c σ i n) (ok : holds c.model σ (signCase true))
    (test : parity c a b) :
    Gives (Soundness.job c.model σ (.op ``Nat.beq [a,b])) (.ctor (if n % 2 == 0 then ``Bool.true else ``Bool.false) []) := by
  unfold parity at test
  split at test <;> try contradiction
  rename_i x y eq
  simp only [Bool.and_eq_true,decide_eq_true_eq] at test
  have l := view_ok inp.closed ok test.1.1 inp.arg.gives
  have r : Returns c (fill σ y) [] (.nat 2) := view_ok inp.closed ok test.1.2 ⟨0,fun _ _ => rfl⟩
  have m : Returns c (bin ``Nat.mod (fill σ x) (fill σ y)) [] (.nat (n % 2)) :=
    .binary (op := fun n k => Spec.numeral c.limit (n%k)) rfl l r
      (numeral_ok inp.limit (bounded_of_le inp.exponent (Nat.mod_le ..)))
  have rem := view_ok inp.closed ok eq m.unapp.unapp.gives
  have z : Returns c (fill σ b) [] (.nat 0) := view_ok inp.closed ok test.2 ⟨0,fun _ _ => rfl⟩
  have ret : Returns c (bin ``Nat.beq (fill σ a) (fill σ b)) [] (.ctor (if n % 2 == 0 then ``Bool.true else ``Bool.false) []) :=
    .binary (op := fun x y => Spec.bool (x == y)) rfl rem z rfl
  exact ret.unapp.unapp.gives

theorem negative_ok {m : Nat} (inp : Inputs c σ (.negSucc m) n)
    (ok : holds c.model σ facts) (test : negative c facts p)
    (pred : σ 4 = lit ((m + 1) ^ n - 1)) :
    Output c (fill σ p) (-(Int.ofNat ((m+1)^n))) := by
  unfold negative at test
  split at test <;> try contradiction
  rename_i x y eq
  obtain ⟨check,test⟩ := Bool.and_eq_true _ _ |>.mp test
  have pow := power inp ok check
  change Gives _ (.nat ((m+1)^n)) at pow
  have pos : 0 < (m+1)^n := Nat.pow_pos (Nat.succ_pos _)
  let odd : Case := ⟨.op ``Nat.pow [x,y],``Nat.succ,[.hole 4]⟩ :: facts
  cases h : (m+1)^n with
  | zero => omega
  | succ k =>
    rw [h] at pow pred
    have facts' : holds c.model σ odd := by
      intro obs mem
      rcases List.mem_cons.mp mem with rfl | mem
      · refine ⟨_,pow,fun _ => ?_⟩
        change some (``Nat.succ, [lit k]) = some (``Nat.succ, [σ 4])
        rw [pred]
        rfl
      · exact ok obs mem
    have hp : Returns c (σ 4) [] (.nat k) := by rw [pred]; exact ⟨1,rfl⟩
    split at test <;> try contradiction
    rename_i w hw
    simp only [Bool.and_eq_true,decide_eq_true_eq] at test
    exact ⟨fill σ w,Soundness.fill_closed inp.closed test.1,
      view_ok inp.closed facts' hw ⟨0,fun _ _ => rfl⟩,
      view_ok inp.closed facts' test.2 hp.gives⟩

theorem signs_ok {f : Expr} (check : validate c f) (inp : Inputs c σ i n)
    (ok : holds c.model σ (signCase (sign i))) (pred : σ 4 = lit (i.natAbs ^ n - 1)) :
    Output c (fill σ (expr f)) (i ^ n) := by
  unfold validate at check
  obtain ⟨pos,neg⟩ := Bool.and_eq_true _ _ |>.mp check
  cases i with
  | ofNat m => exact positive_ok inp ok pos
  | negSucc m =>
    change Output _ _ (if n % 2 = 0 then Int.ofNat ((m+1)^n) else - Int.ofNat ((m+1)^n))
    split at neg <;> try contradiction
    rename_i a b eq
    simp only [Bool.and_eq_true] at neg
    have par := parity_ok inp ok neg.1.1
    split
    · rename_i even
      rw [even] at par
      refine positive_ok inp ?_ neg.1.2
      intro obs mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨_,par,fun _ => rfl⟩
      · exact ok obs mem
    · rename_i odd
      simp only [beq_eq_false_iff_ne.mpr odd, Bool.false_eq_true, ite_false] at par
      refine negative_ok inp ?_ neg.2 pred
      intro obs mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨_,par,fun _ => rfl⟩
      · exact ok obs mem

def eval : Value → Value → Value
  | .int x, .nat n => if Scalar.powOK x.natAbs n then .int (x ^ n) else Scalar.overflow
  | _, _ => .stuck `Int.pow

theorem sound {f : Expr} (checked : validate c f) (ρ : Locals)
    {t u : Spec.Term} {v w : Value} {s : Store} (limit : EnoughBytes c)
    (ct : Closed t) (cu : Closed u)
    (hv : (IntRep c).holds (v,s) t) (hw : (NatRep c).holds (w,s) u) :
    (IntRep c).holds (eval v w,s) (.app (.app (ρ.read f) t) u) := by
  rcases hv with ⟨i,e,bi,a,ca,hi,fi⟩ | ⟨r,e⟩
  · change v = .int i at e
    subst v
    rcases hw with ⟨n,e,bn,hn⟩ | ⟨r,e⟩
    · change w = .nat n at e
      subst w
      by_cases good : Scalar.powOK i.natAbs n
      · let k := i.natAbs ^ n - 1
        let σ := values ρ t u a t k
        have cl : Closed (lit k) := by intro _ _; rfl
        have hc : ∀ j, Closed (σ j) := by
          intro z
          unfold σ values
          split
          · exact slots_closed ct cu ca ct cl ct cu .stuck (by intro _ _; rfl) z
          · exact ρ.closed _
        have test : holds c.model σ (signCase (sign i)) := by
          intro obs mem
          cases List.mem_singleton.mp mem
          exact ⟨_,hi.gives,fun _ => by cases i <;> rfl⟩
        have out := signs_ok checked (i := i) (n := n) ⟨limit,hc,bi,bn,good,fi,hn⟩ test rfl
        have src : fill σ (expr f) = .app (.app (ρ.read f) t) u := by
          simp only [expr, Soundness.fill, σ, fill_op]
          rfl
        rw [src] at out
        refine .inl ⟨i^n,ite_eq_left good,?_,out⟩
        rw [Int.natAbs_pow]
        exact pow_bounded good
      · exact .inr ⟨`scalarLimit,ite_eq_right good⟩
    · change w = .stuck r at e
      subst w
      exact .inr ⟨`Int.pow,rfl⟩
  · change v = .stuck r at e
    subst v
    exact .inr ⟨`Int.pow,rfl⟩

theorem code {p : Program} {Γ : List Slot}
    {i : Nat} {x y : Code} {f a b : Expr}
    (checked : validate c f)
    (bound : i < p.decls.size) (impl : Implements p.decls[i]!.op (.binary eval))
    (lhs : NatCode c p Γ x a .int) (rhs : NatCode c p Γ y b .nat) :
    NatCode c p Γ (.call i #[x,y]) (.app (.app f a) b) .int := by
  apply NatCode.ofSucc
  intro env ρ limit bindings d s valid
  refine Realizes.binaryPrim valid bound impl
    (fun _ h => Realizes.demandOfEval (ty := .int) h (lhs.ready limit bindings))
    (fun _ h => Realizes.demandOfEval (ty := .nat) h (rhs.ready limit bindings)) ?_
  intro v w s₁ s₂ hv hw
  unfold binaryResult
  split
  · exact ScalarType.int.stuck _ _ _ _
  · split
    · exact ScalarType.int.stuck _ _ _ _
    · exact sound checked ρ limit (ρ.read_closed a) (ρ.read_closed b)
        (ScalarType.restate (ty := .int) hv s₂) hw

end Lean.Kernel.VM.Refinement.Integer.Power
