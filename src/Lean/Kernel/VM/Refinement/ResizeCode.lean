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
import all Lean.Kernel.VM.Refinement.NatCtor
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.Word
import all Lean.Kernel.VM.Refinement.WordArithmetic
import all Lean.Kernel.VM.Refinement.Wrapper
import all Lean.Kernel.VM.Refinement.Strict
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

/-!
Validate both branches of a width change. Widening preserves the underlying
number. Narrowing reduces it modulo the new power of two.
-/
namespace Lean.Kernel.VM.Refinement.Word.Resize
open Lean Derive Wrapper Unsigned
open Soundness (Closed Gives fill holds run_ok slots slots_closed)

def input (n : Name) : Pattern := .app (.app (.app (.const n 0) (.hole 0)) (.hole 1)) (.hole 2)

def test (b : Bool) : Case := [⟨.op ``Nat.ble [.hole 0, .hole 1],boolName b,[]⟩]

def layers := [bv,fin]

def result (c : Context) (n : Name) (b : Bool) : Option Pattern := do
  let some (.ctor ``BitVec.ofFin [f]) := Derive.run c.env c.limit (test b) (input n) | none
  let some (.ctor ``Fin.mk [a,pf]) := Derive.run c.env c.limit [] f | none
  if f.bounded 0 && validFields fin a [pf] then some a else none

def check (c : Context) (n : Name) : Bool := Id.run do
  let some p := result c n true | return false
  let some q := result c n false | return false
  let some (.op ``Nat.mod [x,m]) := Derive.run c.env c.limit [] q | return false
  return readLayers c layers 2 p && readLayers c layers 2 x && checkPow c (.hole 1) m

variable {c : Context} {σ : Nat → Spec.Term} {n : Name} {s : Store} {v : Value}
    {w k : Nat} {b : Bool} {a : Pattern}

theorem wrap (ok : result c n b = some a) (cl : ∀ i, Closed (σ i))
    (cond : holds c.model σ (test b)) (arg : (NatRep c).holds (v,s) (fill σ a)) :
    (ty.rep c).holds (v,s) (fill σ (input n)) := by
  simp only [result] at ok
  split at ok <;> try contradiction
  rename_i f rf
  split at ok <;> try contradiction
  rename_i x pf rx
  split at ok <;> try contradiction
  rename_i valid
  have eq : x = a := Option.some.inj ok
  subst x
  have outer : Returns c (fill σ (input n)) [] (.ctor ``BitVec.ofFin [fill σ f]) :=
    .of_gives (run_ok (ctx := c.model) cl cond rf ⟨0,fun _ _ => rfl⟩)
  have inner : Returns c (fill σ f) [] (.ctor ``Fin.mk [fill σ a,fill σ pf]) :=
    .of_gives (run_ok (ctx := c.model) cl (by simp [holds]) rx ⟨0,fun _ _ => rfl⟩)
  exact .inl ⟨_,_,outer,.one (by intro h; cases h) (Soundness.fill_closed cl (Bool.and_eq_true_iff.mp valid).1),.inl ⟨_,_,inner,Wrapper.fields cl (Bool.and_eq_true_iff.mp valid).2,arg⟩⟩

def prim : Value → Value → Value → Value
  | .nat w, .nat k, .nat x => if w ≤ k then .nat x else Scalar.bits k x
  | _,_,_ => .stuck `expectedNat

theorem sound (ok : check c n) (limit : EnoughBytes c) (cl : ∀ i, Closed (σ i))
    (source : Returns c (σ 0) [] (.nat w)) (target : Returns c (σ 1) [] (.nat k))
    (arg : (ty.rep c).holds (v,s) (σ 2)) (live : ∀ reason, v ≠ .stuck reason) :
    (ty.rep c).holds (prim (.nat w) (.nat k) v,s) (fill σ (input n)) := by
  simp only [check,Id.run,pure] at ok
  split at ok <;> try contradiction
  rename_i p hp
  split at ok <;> try contradiction
  rename_i q hq
  split at ok <;> try contradiction
  rename_i a m run
  simp only [Bool.and_eq_true] at ok
  have cond : holds c.model σ (test (w ≤ k)) := by
    have le : Returns c (bin ``Nat.ble (σ 0) (σ 1)) [] (boolHead (w ≤ k)) :=
      .binary (op := fun a b => Spec.bool (a ≤ b)) rfl source target rfl
    intro item h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨_,le.unapp.unapp.gives,fun _ => rfl⟩
  by_cases le : w ≤ k
  · rw [decide_eq_true le] at cond
    obtain ⟨x,rfl,bound,hx⟩ := projectLayers ok.1.1 cl arg live
    rw [prim,ite_eq_left le]
    exact wrap hp cl cond (.inl ⟨x,rfl,bound,hx⟩)
  · rw [decide_eq_false le] at cond
    obtain ⟨x,rfl,bound,hx⟩ := projectLayers ok.1.2 cl arg live
    rw [prim,ite_eq_right le]
    by_cases small : k ≤ Scalar.maxBits
    · have modulus := power limit small ok.2 cl target
      have fit := bounded_of_le bound (Nat.mod_le x (2^k))
      have ret : Returns c (bin ``Nat.mod (fill σ a) (fill σ m)) [] (.nat (x % 2^k)) :=
        .binary (op := fun a b => Spec.numeral c.limit (a%b)) rfl hx modulus (numeral_ok limit fit)
      refine wrap hq cl cond (.inl ⟨_,?_,fit,.of_gives
        (run_ok (ctx := c.model) cl (by simp [holds]) run ret.unapp.unapp.gives)⟩)
      simp [Scalar.bits,small,Nat.shiftLeft_eq]
    · exact .inr ⟨`scalarLimit,ite_eq_right small⟩

theorem code {pr : Program} {Γ : List Slot} {i : Nat} {x y z : Code} {l r e : Expr}
    (ok : check c n) (link : StrictLink pr i prim)
    (source : NatCode c pr Γ x l .nat) (target : NatCode c pr Γ y r .nat)
    (arg : NatCode c pr Γ z e ty) :
    NatCode c pr Γ (.call i #[x,y,z]) (.app (.app (.app (.const n []) l) r) e) ty := by
  apply NatCode.ofSucc
  intro env ρ limit bindings fuel s valid
  refine Realizes.strictTernary valid link
    (fun _ h => Realizes.demandOfEval (ty := .nat) h (source.ready limit bindings))
    (fun _ h => Realizes.demandOfEval (ty := .nat) h (target.ready limit bindings))
    (fun _ h => Realizes.demandOfEval (ty := ty) h (arg.ready limit bindings)) ?_
  intro u t v s₀ s₁ s₂ hu ht hv
  rcases hu with ⟨w,hu,_,hw⟩ | ⟨why,hu⟩
  · change u = .nat w at hu
    subst u
    rcases ht with ⟨k,ht,_,hk⟩ | ⟨why,ht⟩
    · change t = .nat k at ht
      subst t
      by_cases dead : ∃ reason, v = .stuck reason
      · obtain ⟨why,rfl⟩ := dead
        exact ty.stuck _ _ _ _
      have live := fun why h => dead ⟨why,h⟩
      have hc := ρ.read_closed e
      have cl := slots_closed (ρ.read_closed l) (ρ.read_closed r) hc hc hc hc hc
      have result := sound ok limit cl hw hk hv live
      change (ty.rep c).holds (binaryResult (prim (.nat w)) (.nat k) v,s₂) _
      have same : binaryResult (prim (.nat w)) (.nat k) v = prim (.nat w) (.nat k) v := by
        cases v <;> try rfl
        exact False.elim (live _ rfl)
      rw [same]
      exact result
    · change t = .stuck why at ht
      subst t
      exact ty.stuck _ _ _ _
  · change u = .stuck why at hu
    subst u
    exact ty.stuck _ _ _ _

end Lean.Kernel.VM.Refinement.Word.Resize

namespace Lean.Kernel.VM.Refinement
open Lean

def Word.Resize.link (key : Name) :
    Option (PLift (builtin? key = some (.ternary 7 Word.Resize.prim))) :=
  match key with
  | ``BitVec.setWidth => some ⟨rfl⟩
  | ``BitVec.zeroExtend => some ⟨rfl⟩
  | ``BitVec.truncate => some ⟨rfl⟩
  | _ => none

end Lean.Kernel.VM.Refinement
