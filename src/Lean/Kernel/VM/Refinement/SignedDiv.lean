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
import all Lean.Kernel.VM.Refinement.WordSlice
import all Lean.Kernel.VM.Refinement.WordSliceCode
import all Lean.Kernel.VM.Refinement.BitTest
import all Lean.Kernel.VM.Refinement.Ternary

import all Lean.Kernel.VM.Refinement.Order
import all Lean.Kernel.VM.Refinement.DefinitionCheck
import all Lean.Kernel.VM.Refinement.Decision

/-!
Signed division and truncating remainder branch on both sign bits. Derive
the four branches from the matcher. Reuse unsigned division and negation.
-/
namespace Lean.Kernel.VM.Refinement.Word.SignedDiv
open Lean Derive Unsigned
open Soundness (Closed Gives fill holds slots slots_closed)
open Integer.Order (view view_ok)

def name (rem : Bool) := if rem then ``BitVec.srem else ``BitVec.sdiv
def plain (rem : Bool) := if rem then ``BitVec.umod else ``BitVec.udiv
def op (rem : Bool) : Plain := if rem then .mod else .div

def select : Pattern := .app (.app (.app (.app (.app (.app (.app (.const ``BitVec.sdiv.match_1 1)
  (.hole 0)) (.hole 1)) (.hole 2)) (.hole 3)) (.hole 4)) (.hole 5)) (.hole 6)

def signs (a b : Bool) : Case := [⟨.call 1 [],boolName a,[]⟩,⟨.call 2 [],boolName b,[]⟩]
def index (a b : Bool) := 3 + 2 * a.toNat + b.toNat
def route (c : Context) (a b : Bool) :=
  decide (view c (signs a b) select = some (.call (index a b) [.const ``Unit.unit 0]))

def neg (w : Spec.Term) (n : Bool) (x : Spec.Term) : Spec.Term :=
  if n then bin ``BitVec.neg w x else x

def branch (rem a b : Bool) (w x y : Spec.Term) :=
  neg w (if rem then a else a != b) (.app (bin (plain rem) w (neg w a x)) (neg w b y))

def motive (w : Spec.Term) : Spec.Term := .lam (.lam (.app (.const ``BitVec 0) w))

def args (rem : Bool) (w x y : Spec.Term) :=
  slots (motive w) (bin ``BitVec.msb w x) (bin ``BitVec.msb w y)
    (.lam (branch rem false false w x y)) (.lam (branch rem false true w x y))
    (.lam (branch rem true false w x y)) (.lam (branch rem true true w x y))

def body (rem : Bool) : Spec.Term :=
  let arm := fun a b => Spec.Term.lam (branch rem a b (.var 3) (.var 2) (.var 1))
  .lam (.lam (.lam (fill (slots (motive (.var 4)) (bin ``BitVec.msb (.var 2) (.var 1))
    (bin ``BitVec.msb (.var 2) (.var 0)) (arm false false) (arm false true) (arm true false)
    (arm true true)) select)))

def operands (rem : Bool) : Pattern :=
  .app (.app (.app (.const (plain rem) 0) (.hole 2)) (.hole 0)) (.hole 1)

structure Rules (c : Context) (rem : Bool) : Prop where
  defn : Definition c.env (name rem) 0 (body rem)
  route : ∀ a b, route c a b
  test : BitTest.sign c
  neg : Slice.checkNeg c
  math : (op rem).check c layers (operands rem)

def rules (c : Context) (rem : Bool) : Option (PLift (Rules c rem)) := do
  let d ← Definition.checkBody c.env (name rem) 0 (body rem)
  if ok : (route c false false ∧ route c false true ∧ route c true false ∧ route c true true) ∧
      BitTest.sign c ∧ Slice.checkNeg c ∧ (op rem).check c layers (operands rem) then
    return ⟨⟨d.down,by intro a b; cases a <;> cases b <;> simp [ok.1],ok.2.1,ok.2.2.1,ok.2.2.2⟩⟩
  else none

variable {c : Context} {σ : Nat → Spec.Term} {w x y : Spec.Term}
  {a b rem : Bool} {n i j : Nat} {s : Store}

theorem branchClosed (rem a b : Bool) (hw : Closed w) (hx : Closed x) (hy : Closed y) :
    Closed (branch rem a b w x y) := by
  intro t d
  unfold Closed at hw hx hy
  cases rem <;> cases a <;> cases b <;> simp [branch,neg,bin,Spec.subst,hw,hx,hy]

theorem argsClosed (rem : Bool) (hw : Closed w) (hx : Closed x) (hy : Closed y) :
    ∀ i, Closed (args rem w x y i) := by
  unfold Closed at hw hx hy
  refine slots_closed ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro t d
    simp [motive, Spec.subst, hw]
  · intro t d
    simp [bin,Spec.subst,hw,hx]
  · intro t d
    simp [bin,Spec.subst,hw,hy]
  all_goals
    intro t d
    rw [Spec.subst, branchClosed _ _ _ hw hx hy]

theorem Rules.dispatch (r : Rules c rem) (hw : Closed w) (hx : Closed x) (hy : Closed y)
    (left : Returns c (bin ``BitVec.msb w x) [] (boolHead a))
    (right : Returns c (bin ``BitVec.msb w y) [] (boolHead b)) :
    Observes c (.app (bin (name rem) w x) y) (branch rem a b w x y) := by
  have delta := r.defn.reduces (c := c) (by cases rem <;> rfl)
  have reduce : Reduces c (.app (bin (name rem) w x) y) (fill (args rem w x y) select) := by
    have h := ((((delta.app w).trans Reduces.raw).app x).trans Reduces.raw).app y
    have g := h.trans Reduces.raw
    unfold Closed at hw hx
    cases rem <;> simpa [body,args,motive,branch,SignedDiv.neg,bin,select,fill,slots,Spec.subst,hw,hx] using g
  let σ := args rem w x y
  have known : holds c.model σ (signs a b) := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact ⟨_,left.gives,fun _ => rfl⟩
    · obtain rfl := List.mem_singleton.mp ht
      exact ⟨_,right.gives,fun _ => rfl⟩
  intro v hv
  refine reduce (view_ok (argsClosed rem hw hx hy) known (of_decide_eq_true (r.route a b)) ?_)
  have choose : σ (index a b) = .lam (branch rem a b w x y) := by cases a <;> cases b <;> rfl
  change Gives (Soundness.call _ (σ (index a b)) [.const ``Unit.unit 0]) _
  rw [choose]
  exact (Reduces.raw (x := .const ``Unit.unit 0) (b := branch rem a b w x y)
    (by rw [branchClosed rem a b hw hx hy]; exact hv)).unapp.gives

theorem sign (ok : BitTest.sign c) (limit : EnoughBytes c)
    (cw : Closed w) (cx : Closed x) (fit : Scalar.bounded n) (len : Returns c w [] (.nat n))
    (arg : (ty.rep c).holds (.nat i,s) x) :
    Returns c (bin ``BitVec.msb w x) [] (boolHead (Scalar.signBit n i)) := by
  have cl := slots_closed cw cx cw cw cw cw cw
  rw [Scalar.signBit,show (n != 0) = decide (0 < n) by cases n <;> simp]
  exact BitTest.guarded_ok ok limit cl fit len (BitTest.readWord cl arg) (BitTest.readZero cl)

theorem maybeNeg (ok : Slice.checkNeg c) (limit : EnoughBytes c)
    (cw : Closed w) (cx : Closed x) (small : n ≤ Scalar.maxBits) (len : Returns c w [] (.nat n))
    (arg : (ty.rep c).holds (.nat i,s) x) :
    (ty.rep c).holds (.nat (Scalar.negateIf n a i),s) (neg w a x) := by
  cases a
  · exact arg
  · have h := Slice.neg_ok ok limit (slots_closed cw cx cw cw cw cw cw) small len arg
    rwa [Scalar.bits,ite_eq_left small] at h

theorem Rules.eval (r : Rules c rem) (limit : EnoughBytes c)
    (cw : Closed w) (cx : Closed x) (cy : Closed y)
    (fit : Scalar.bounded n) (small : n ≤ Scalar.maxBits) (len : Returns c w [] (.nat n))
    (left : (ty.rep c).holds (.nat i,s) x) (right : (ty.rep c).holds (.nat j,s) y) :
    (ty.rep c).holds (Scalar.signedDiv rem n i j,s) (.app (bin (name rem) w x) y) := by
  let a := Scalar.signBit n i
  let b := Scalar.signBit n j
  have l := sign r.test limit cw cx fit len left
  have h := sign r.test limit cw cy fit len right
  refine ScalarType.observes (ty := ty) ?_ (r.dispatch cw cx cy l h)
  let u := SignedDiv.neg w a x
  let v := SignedDiv.neg w b y
  have cu : Closed u := by
    intro t d
    unfold u SignedDiv.neg
    split
    · simp [bin,Spec.subst,cw t d,cx t d]
    · exact cx t d
  have cv : Closed v := by
    intro t d
    unfold v SignedDiv.neg
    split
    · simp [bin,Spec.subst,cw t d,cy t d]
    · exact cy t d
  have math := Plain.sound r.math limit (slots_closed cu cv cw cw cw cw cw)
    (maybeNeg (a := a) r.neg limit cw cx small len left)
    (maybeNeg (a := b) r.neg limit cw cy small len right) (fun _ => nofun) (fun _ => nofun)
  have cq : Closed (.app (bin (plain rem) w u) v) := by
    intro t d
    simp [bin,Spec.subst,cw t d,cu t d,cv t d]
  have result := maybeNeg (a := if rem then a else a != b) (i := (op rem).fn (Scalar.negateIf n a i)
    (Scalar.negateIf n b j)) r.neg limit cw cq small len (s := s) math
  cases rem <;> exact result

end Lean.Kernel.VM.Refinement.Word.SignedDiv
