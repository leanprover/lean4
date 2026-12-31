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

/-! Relate the signed VM value to the two constructors of Int in the specification. -/

namespace Lean.Kernel.VM.Refinement.Integer
open Lean Derive
open Soundness (Closed Gives fill run_ok holds slots slots_closed)

def ctor (neg : Bool) := if neg then ``Int.negSucc else ``Int.ofNat
def unbox (abs : Bool) := if abs then ``Int.natAbs else ``Int.toNat

def convert (f : Name) : Pattern := .app (.const f 0) (.hole 0)
def checkCtor (c : Context) (neg : Bool) :=
  decide (Derive.run c.env c.limit [] (convert (ctor neg)) = some (.ctor (ctor neg) [.hole 0]))

def test (neg : Bool) : Case := [⟨.call 0 [],ctor neg,[.hole 1]⟩]

def checkRead (c : Context) (abs : Bool) : Bool :=
  let p := convert (unbox abs)
  decide (Derive.run c.env c.limit (test false) p = some (.call 1 [])) &&
    decide (Derive.run c.env c.limit (test true) p =
      some (if abs then .op ``Nat.succ [.hole 1] else .num 0))

def op (neg : Bool) (x : Nat) : Value :=
  if neg then Scalar.integer (.negSucc x) else .int (.ofNat x)

def read (abs : Bool) (x : Int) : Value :=
  if abs then .nat x.natAbs else .nat x.toNat

variable {c : Context} {t : Spec.Term} {neg abs : Bool} {v : Value} {s : Store}

theorem packed {u : Spec.Term} {x : Nat} (closed : Closed t) (bound : Scalar.bounded x)
    (head : Returns c u [] (.ctor (ctor neg) [t])) (ret : Returns c t [] (.nat x)) :
    (IntRep c).holds (op neg x,s) u := by
  cases neg
  · exact .inl ⟨.ofNat x, rfl, bound, t, closed, head, ret⟩
  · by_cases hx : Scalar.bounded (Int.negSucc x).natAbs
    · exact .inl ⟨.negSucc x, ite_eq_left hx, hx, t, closed, head, ret⟩
    · exact .inr ⟨`scalarLimit, ite_eq_right hx⟩

theorem construct (ok : checkCtor c neg) (closed : Closed t) (h : (NatRep c).holds (v,s) t) :
    (IntRep c).holds (unaryResult (fun v => match v with
      | .nat x => op neg x
      | _ => .stuck `expectedNat) v,s) (.app (.const (ctor neg) 0) t) := by
  rcases h with ⟨x, e, bound, ret⟩ | ⟨r,e⟩
  · change v = .nat x at e
    subst v
    have hc := slots_closed closed closed closed closed closed closed closed
    have head : Returns c (.app (.const (ctor neg) 0) t) [] (.ctor (ctor neg) [t]) :=
      .of_gives (run_ok (ctx := c.model) hc (by simp [holds]) (of_decide_eq_true ok) ⟨0,fun _ _ => rfl⟩)
    exact packed closed bound head ret
  · change v = .stuck r at e
    subst v
    exact .inr ⟨r,rfl⟩

theorem project (ok : checkRead c abs) (limit : EnoughBytes c)
    (closed : Closed t) (h : (IntRep c).holds (v,s) t) :
    (NatRep c).holds (unaryResult (fun v => match v with
      | .int x => read abs x
      | _ => .stuck `expectedInt) v,s) (.app (.const (unbox abs) 0) t) := by
  rcases h with ⟨i, e, bound, a, ha, head, field⟩ | ⟨r,e⟩
  · change v = .int i at e
    subst v
    have hc := slots_closed closed ha closed closed closed closed closed
    simp only [checkRead, Bool.and_eq_true, decide_eq_true_eq] at ok
    cases i with
    | ofNat x =>
      have facts : holds c.model (slots t a t t t t t) (test false) := by
        intro z hz
        cases List.mem_singleton.mp hz
        exact ⟨_,head.gives,fun _ => rfl⟩
      have result := run_ok hc facts ok.1 field.gives
      cases abs <;> exact .inl ⟨x, rfl, bound, .of_gives result⟩
    | negSucc x =>
      have facts : holds c.model (slots t a t t t t t) (test true) := by
        intro z hz
        cases List.mem_singleton.mp hz
        exact ⟨_,head.gives,fun _ => rfl⟩
      cases abs
      · exact .inl ⟨0, rfl, rfl, .of_gives (run_ok hc facts ok.2 ⟨0,fun _ _ => rfl⟩)⟩
      · have hx : Returns c a [] (.nat x) := field
        exact .inl ⟨x+1, rfl, bound, .of_gives (run_ok hc facts ok.2 (hx.succ limit bound).unapp.gives)⟩
  · change v = .stuck r at e
    subst v
    exact .inr ⟨r,rfl⟩

end Lean.Kernel.VM.Refinement.Integer
