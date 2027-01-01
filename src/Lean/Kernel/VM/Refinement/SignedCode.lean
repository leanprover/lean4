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
import all Lean.Kernel.VM.Refinement.Unsigned
import all Lean.Kernel.VM.Refinement.WordArithmetic
import all Lean.Kernel.VM.Refinement.Wrapper
import all Lean.Kernel.VM.Refinement.Strict
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Refinement.Signed
import all Lean.Kernel.VM.Refinement.Decision

/-! Connect signed conversion and comparison to saturated VM primitive calls. -/

namespace Lean.Kernel.VM.Refinement.Word.Signed
open Lean

def convert : Value → Value → Value
  | .nat n,.nat x => if n ≤ Scalar.maxBits then .int (Scalar.signed n x) else .stuck `scalarLimit
  | _,_ => .stuck `expectedNat

def compare (strict : Bool) : Value → Value → Value → Value
  | .nat n,.nat x,.nat y =>
    if n ≤ Scalar.maxBits then .bool (Integer.Order.answer strict (Scalar.signed n x) (Scalar.signed n y))
    else .stuck `scalarLimit
  | _,_,_ => .stuck `expectedNat

variable {c : Context} {pr : Program} {Γ : List Slot} {i : Nat} {x y z : Code}
  {w a b : Expr} {strict : Bool}

theorem convertCode (ok : Valid c)
    (bound : i < pr.decls.size) (impl : Implements pr.decls[i]!.op (.binary convert))
    (len : NatCode c pr Γ x w .nat) (arg : NatCode c pr Γ y a ty) :
    NatCode c pr Γ (.call i #[x,y]) (.app (.app (.const ``BitVec.toInt []) w) a) .int := by
  apply NatCode.ofSucc
  intro env ρ limit bindings fuel s valid
  refine Realizes.binaryPrim valid bound impl
    (fun _ h => Realizes.demandOfEval (ty := .nat) h (len.ready limit bindings))
    (fun _ h => Realizes.demandOfEval (ty := ty) h (arg.ready limit bindings)) ?_
  intro u v s₁ s₂ hu hv
  rcases hu with ⟨n,eq,_,hw⟩|⟨why,eq⟩
  · change u = .nat n at eq
    subst u
    by_cases dead : ∃ e, v = .stuck e
    · obtain ⟨_,rfl⟩ := dead
      exact ScalarType.int.stuck _ _ _ _
    by_cases nw : n ≤ Scalar.maxBits
    · obtain ⟨x,rfl,res⟩ := ok.convert limit nw (ρ.read_closed w) (ρ.read_closed a) hw hv
        (fun why h => dead ⟨why,h⟩)
      change (IntRep c).holds (convert (.nat n) (.nat x),s₂) _
      rw [convert,ite_eq_left nw]
      exact res
    · cases v <;> try exact ScalarType.int.stuck _ _ _ _
      exact .inr ⟨`scalarLimit,ite_eq_right nw⟩
  · change u = .stuck why at eq
    subst u
    exact ScalarType.int.stuck _ _ _ _

def extend (n : Nat) := Scalar.unary fun x => .int (Scalar.signed n x)

def fixed? : (n : Name) → Option {k : Nat // builtin? n = some (extend k)}
  | .str ns "toInt" => do
    let ⟨t, h⟩ ← Unsigned.FixedType.parse? ns
    if s : t.isSigned then
      return ⟨t.bits, by subst h; cases t <;> first | contradiction | rfl⟩
    else none
  | _ => none

theorem fixedCode {n : Nat} (ok : Valid c) (small : n ≤ Scalar.maxBits)
    (bound : i < pr.decls.size) (impl : Implements pr.decls[i]!.op (extend n))
    (size : ∀ ρ : Locals, Returns c (ρ.read w) [] (.nat n))
    (arg : NatCode c pr Γ x a ty) :
    NatCode c pr Γ (.call i #[x]) (.app (.app (.const ``BitVec.toInt []) w) a) .int := by
  apply NatCode.ofSucc
  intro env ρ limit bindings fuel s valid
  refine Realizes.unaryPrim valid bound impl
    (fun _ h => Realizes.demandOfEval (ty := ty) h (arg.ready limit bindings)) ?_
  intro v t hv
  by_cases dead : ∃ e, v = .stuck e
  · obtain ⟨_,rfl⟩ := dead
    exact ScalarType.int.stuck _ _ _ _
  obtain ⟨x,rfl,res⟩ := ok.convert limit small (ρ.read_closed w) (ρ.read_closed a) (size ρ) hv
    (fun why h => dead ⟨why,h⟩)
  exact res

theorem compareCode (ok : Rules c strict) (link : StrictLink pr i (compare strict))
    (len : NatCode c pr Γ x w .nat) (lhs : NatCode c pr Γ y a ty) (rhs : NatCode c pr Γ z b ty) :
    NatCode c pr Γ (.call i #[x,y,z]) (.app (.app (.app (.const (name strict) []) w) a) b) .bool := by
  apply NatCode.ofSucc
  intro env ρ limit bindings fuel s valid
  refine Realizes.strictTernary valid link
    (fun _ h => Realizes.demandOfEval (ty := .nat) h (len.ready limit bindings))
    (fun _ h => Realizes.demandOfEval (ty := ty) h (lhs.ready limit bindings))
    (fun _ h => Realizes.demandOfEval (ty := ty) h (rhs.ready limit bindings)) ?_
  intro u v t s₁ s₂ s₃ hu hv ht
  rcases hu with ⟨n,eq,_,hw⟩|⟨why,eq⟩
  · change u = .nat n at eq
    subst u
    by_cases dead : ∃ e, v = .stuck e
    · obtain ⟨_,rfl⟩ := dead
      exact ScalarType.bool.stuck _ _ _ _
    by_cases dead' : ∃ e, t = .stuck e
    · obtain ⟨_,rfl⟩ := dead'
      cases v <;> exact ScalarType.bool.stuck _ _ _ _
    have live := fun why h => dead ⟨why,h⟩
    have live' := fun why h => dead' ⟨why,h⟩
    have cw := ρ.read_closed w
    have ca := ρ.read_closed a
    have cb := ρ.read_closed b
    by_cases nw : n ≤ Scalar.maxBits
    · obtain ⟨x,rfl,left⟩ := ok.word.convert limit nw cw ca hw hv live
      obtain ⟨y,rfl,right⟩ := ok.word.convert limit nw cw cb hw ht live'
      change (BoolRep c).holds (compare strict (.nat n) (.nat x) (.nat y),s₃) _
      rw [compare,ite_eq_left nw]
      exact .inl ⟨_,rfl,ok.reflect limit cw ca cb left right⟩
    · obtain ⟨x,rfl,_,_⟩ := Unsigned.projectLayers ok.word.read (Soundness.slots_closed cw ca ca ca ca ca ca) hv live
      obtain ⟨y,rfl,_,_⟩ := Unsigned.projectLayers ok.word.read (Soundness.slots_closed cw cb cb cb cb cb cb) ht live'
      exact .inr ⟨`scalarLimit,ite_eq_right nw⟩
  · change u = .stuck why at eq
    subst u
    exact ScalarType.bool.stuck _ _ _ _

end Lean.Kernel.VM.Refinement.Word.Signed
