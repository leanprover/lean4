/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.Binary
import all Lean.Kernel.VM.Refinement.Integer
import all Lean.Kernel.VM.Refinement.IntegerArithmetic
import all Lean.Kernel.VM.Refinement.IntegerNeg
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Order
import all Lean.Kernel.VM.Refinement.OrderProofs
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

/-! Integer primitives that take natural arguments and inspect a natural constructor. -/

namespace Lean.Kernel.VM.Core.NatToInt
open Lean Derive Refinement
open Refinement.Integer Integer.Arithmetic
open Soundness (Closed holds slots slots_closed)

variable {c : Refinement.Context} {s : Store}

def sub (v w : Value) : Value :=
  match v, w with
  | .nat x, .nat y => .int (Int.subNatNat x y)
  | _, _ => .stuck `expectedNat

def diff : Plan := .split ⟨.sub,.y,.x⟩ (some ⟨.sub,.x,.y⟩)

def args : Pattern := .app (.app (.const ``Int.subNatNat 0) (.hole 2)) (.hole 3)

theorem sub_ok (check : diff.check c [] args) : Fusion.Binary c ``Int.subNatNat sub .nat .int := by
  intro s v w t u limit ct cu hv hw
  rcases hv with ⟨x, ev, bx, hx⟩ | ⟨r,ev⟩
  · change v = .nat x at ev
    subst v
    rcases hw with ⟨y, ew, by', hy⟩ | ⟨r,ew⟩
    · change w = .nat y at ew
      subst w
      have eq : diff.val x y = Int.subNatNat x y := by
        simp [diff, Plan.val, Calc.val, Op.fn, Atom.val, Int.subNatNat]
        cases y - x <;> rfl
      have bounded : Scalar.bounded (diff.val x y).natAbs := by
        rw [eq]
        unfold Int.subNatNat
        split
        · exact bounded_of_le bx (Nat.sub_le x y)
        · exact bounded_of_le by' (by simp; omega)
      let pred := Integer.Order.lit (diff.counter x y)
      have predClosed : Closed pred := by intro _ _; rfl
      have inputs : Inputs c (slots t u t u pred t u) x y :=
        ⟨limit,slots_closed ct cu ct cu predClosed ct cu,
          (bounded_iff _).mp bx,(bounded_iff _).mp by',hx,hy⟩
      obtain ⟨z,cz,head,field⟩ := Plan.sound inputs (by simp [holds]) check rfl
      exact .inl ⟨diff.val x y,congrArg Value.int eq.symm,bounded,z,cz,head,
        field (Nat.le_of_lt (Order.field_bound bounded))⟩
    · change w = .stuck r at ew
      subst w
      exact ScalarType.int.stuck _ _ _ _
  · change v = .stuck r at ev
    subst v
    exact ScalarType.int.stuck _ _ _ _

def neg : Value → Value
  | .nat x => .int (-(x : Int))
  | _ => .stuck `expectedNat

def zero : Case := [⟨.call 0 [], ``Nat.zero, []⟩]
def succ : Case := [⟨.call 0 [], ``Nat.succ, [.hole 1]⟩]

def checkNegOfNat (c : Refinement.Context) :=
  checkResult c zero (convert ``Int.negOfNat) ``Int.ofNat (.num 0) &&
  checkResult c succ (convert ``Int.negOfNat) ``Int.negSucc (.call 1 [])

theorem neg_ok {v : Value} {t : Spec.Term} (ok : checkNegOfNat c) (ct : Closed t)
    (arg : (NatRep c).holds (v,s) t) :
    (IntRep c).holds (unaryResult neg v,s) (.app (.const ``Int.negOfNat 0) t) := by
  rcases arg with ⟨x,ev,bound,hx⟩ | ⟨r,ev⟩
  · change v = .nat x at ev
    subst v
    simp only [checkNegOfNat, Bool.and_eq_true] at ok
    cases x with
    | zero =>
      have facts : holds c.model (slots t t t t t t t) zero := by
        intro obs mem
        obtain rfl := List.mem_singleton.mp mem
        exact ⟨_,hx.gives,fun _ => rfl⟩
      exact .inl ⟨.ofNat 0,rfl,bound,checkedResult (i := .ofNat 0) ok.1
        (slots_closed ct ct ct ct ct ct ct) facts ⟨0,fun _ _ => rfl⟩⟩
    | succ n =>
      let u := Spec.Term.lit (.natVal n)
      have cu : Closed u := by intro _ _; rfl
      have facts : holds c.model (slots t u t t t t t) succ := by
        intro obs mem
        obtain rfl := List.mem_singleton.mp mem
        exact ⟨_,hx.gives,fun _ => rfl⟩
      have pred : Returns c u [] (.nat n) := ⟨1,rfl⟩
      exact .inl ⟨.negSucc n,rfl,bound,checkedResult (i := .negSucc n) ok.2
        (slots_closed ct cu ct ct ct ct ct) facts pred.gives⟩
  · change v = .stuck r at ev
    subst v
    exact .inr ⟨r,rfl⟩

theorem codeNeg {p : Program} {Γ : List Slot} {i : Nat} {x : Code} {e : Expr}
    (ok : checkNegOfNat c) (bound : i < p.decls.size)
    (impl : Implements p.decls[i]!.op (.unary neg)) (arg : NatCode c p Γ x e .nat) :
    NatCode c p Γ (.call i #[x]) (.app (.const ``Int.negOfNat []) e) .int := by
  apply NatCode.ofSucc
  intro env ρ limit bindings d s valid
  refine Realizes.unaryPrim valid bound impl
    (fun _ h => Realizes.demandOfEval (ty := .nat) h (arg.ready limit bindings)) ?_
  exact fun v s h => neg_ok ok (ρ.read_closed e) h

end Lean.Kernel.VM.Core.NatToInt
