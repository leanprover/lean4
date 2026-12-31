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
import all Lean.Kernel.VM.Refinement.NatCtor
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

import all Lean.Kernel.VM.Refinement.Integer
import all Lean.Kernel.VM.Refinement.NatCode

/-! Negation inspects the natural number field only in the nonnegative case. -/

namespace Lean.Kernel.VM.Refinement.Integer
open Lean Derive
open Soundness (Closed Gives fill run_ok holds slots slots_closed)

def negSource (overload : Bool) (x : Expr) : Expr :=
  if overload then .app (.app (.app (.const ``Neg.neg [.zero]) (.const ``Int []))
    (.const ``Int.instNegInt [])) x
  else .app (.const ``Int.neg []) x

def negPattern (overload : Bool) : Pattern :=
  if overload then .app (.app (.app (.const ``Neg.neg 1) (.const ``Int 0))
    (.const ``Int.instNegInt 0)) (.hole 0)
  else convert ``Int.neg

def checkResult (c : Context) (facts : Case) (p : Pattern) (name : Name) (field : Head) : Bool :=
  match Derive.run c.env c.limit facts p with
  | some (.ctor n [x]) =>
    decide (n = name) && x.bounded 0 && decide (Derive.run c.env c.limit facts x = some field)
  | _ => false

def zeroCase : Case := ⟨.call 1 [],``Nat.zero,[]⟩ :: test false
def succCase : Case := ⟨.call 1 [],``Nat.succ,[.hole 2]⟩ :: test false

def checkNeg (c : Context) (overload : Bool) :=
  let p := negPattern overload
  checkResult c (test true) p ``Int.ofNat (.op ``Nat.succ [.hole 1]) &&
  checkResult c zeroCase p ``Int.ofNat (.num 0) &&
  checkResult c succCase p ``Int.negSucc (.call 2 [])

variable {c : Context} {σ : Nat → Spec.Term} {facts : Case} {p : Pattern} {s : Store}

theorem checkedResult {i : Int} {field : Head}
    (checked : checkResult c facts p (intCtor i) field)
    (hc : ∀ j, Closed (σ j)) (ok : holds c.model σ facts)
    (ret : Gives (Soundness.job c.model σ field) (.nat (intField i))) :
    ∃ b, Closed b ∧ Returns c (fill σ p) [] (.ctor (intCtor i) [b]) ∧
      Returns c b [] (.nat (intField i)) := by
  unfold checkResult at checked
  split at checked
  · rename_i n x proof
    simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
    rw [checked.1.1] at proof
    exact ⟨fill σ x,Soundness.fill_closed hc checked.1.2,
      .of_gives (run_ok hc ok proof ⟨0,fun _ _ => rfl⟩),.of_gives (run_ok hc ok checked.2 ret)⟩
  · contradiction

def negate : Value → Value
  | .int x => .int (-x)
  | _ => .stuck `expectedInt

theorem negateField {overload : Bool} (ok : checkNeg c overload) (limit : EnoughBytes c)
    (ρ : Locals) (e : Expr) {a : Spec.Term} {i : Int}
    (small : Scalar.bounded (intField (-i))) (ha : Closed a)
    (head : Returns c (ρ.read e) [] (.ctor (intCtor i) [a]))
    (field : Returns c a [] (.nat (intField i))) :
    ∃ b, Closed b ∧ Returns c (ρ.read (negSource overload e)) [] (.ctor (intCtor (-i)) [b]) ∧
      Returns c b [] (.nat (intField (-i))) := by
  let t := ρ.read e
  have ct := ρ.read_closed e
  have src (u : Spec.Term) : ρ.read (negSource overload e) =
      fill (slots t a u t t t t) (negPattern overload) := by cases overload <;> rfl
  simp only [checkNeg, Bool.and_eq_true] at ok
  cases i with
  | negSucc x =>
    rw [src t]
    have ht : holds c.model (slots t a t t t t t) (test true) := by
      intro z hz
      cases List.mem_singleton.mp hz
      exact ⟨_,head.gives,fun _ => rfl⟩
    have f : Returns c a [] (.nat x) := field
    exact checkedResult (i := .ofNat (x + 1)) ok.1.1 (slots_closed ct ha ct ct ct ct ct)
      ht (f.succ limit small).unapp.gives
  | ofNat x =>
    cases x with
    | zero =>
      rw [src t]
      have ht : holds c.model (slots t a t t t t t) zeroCase := by
        intro z hz
        simp only [zeroCase,test,List.mem_cons,List.not_mem_nil,or_false] at hz
        rcases hz with rfl | rfl
        · exact ⟨_,field.gives,fun _ => rfl⟩
        · exact ⟨_,head.gives,fun _ => rfl⟩
      exact checkedResult (i := .ofNat 0) ok.1.2 (slots_closed ct ha ct ct ct ct ct)
        ht ⟨0,fun _ _ => rfl⟩
    | succ x =>
      let u := Spec.Term.lit (.natVal x)
      rw [src u]
      have ht : holds c.model (slots t a u t t t t) succCase := by
        intro z hz
        simp only [succCase,test,List.mem_cons,List.not_mem_nil,or_false] at hz
        rcases hz with rfl | rfl
        · exact ⟨_,field.gives,fun _ => rfl⟩
        · exact ⟨_,head.gives,fun _ => rfl⟩
      have cu : Closed u := by intro _ _; rfl
      have hx : Returns c u [] (.nat x) := ⟨1,rfl⟩
      exact checkedResult (i := .negSucc x) ok.2 (slots_closed ct ha cu ct ct ct ct)
        ht hx.gives

theorem negation {overload : Bool} (ok : checkNeg c overload) (limit : EnoughBytes c)
    (ρ : Locals) (e : Expr) (v : Value) (h : (IntRep c).holds (v,s) (ρ.read e)) :
    (IntRep c).holds (unaryResult negate v,s) (ρ.read (negSource overload e)) := by
  rcases h with ⟨i, eq, bound, a, ha, head, field⟩ | ⟨r,eq⟩
  · change v = .int i at eq
    subst v
    have small : Scalar.bounded (intField (-i)) := by
      apply (bounded_iff _).2
      apply Nat.lt_of_le_of_lt _ ((bounded_iff _).1 bound)
      rw [← Int.natAbs_neg i]
      generalize -i = v
      cases v <;> simp [intField,Int.natAbs]
    exact .inl ⟨-i,rfl,by simpa only [Int.natAbs_neg] using bound,
      negateField ok limit ρ e small ha head field⟩
  · change v = .stuck r at eq
    subst v
    exact .inr ⟨r,rfl⟩

theorem codeNeg {overload : Bool} {p : Program} {Γ : List Slot} {i : Nat} {x : Code} {e : Expr}
    (ok : checkNeg c overload) (bound : i < p.decls.size)
    (impl : Implements p.decls[i]!.op (.unary negate)) (arg : NatCode c p Γ x e .int) :
    NatCode c p Γ (.call i #[x]) (negSource overload e) .int := by
  apply NatCode.ofSucc
  intro env ρ limit bindings d s valid
  refine Realizes.unaryPrim valid bound impl
    (fun _ h => Realizes.demandOfEval (ty := .int) h (arg.ready limit bindings)) ?_
  exact fun v s h => negation ok limit ρ e v h

end Lean.Kernel.VM.Refinement.Integer
