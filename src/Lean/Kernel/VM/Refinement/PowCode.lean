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
import all Lean.Kernel.VM.Refinement.PowRules
import all Lean.Kernel.VM.Refinement.PowRun
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.Strict
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec

/-! Connect the modular exponentiation primitive to its derived equations. -/

namespace Lean.Kernel.VM.Refinement
open Lean

def Power.prim : Value → Value → Value → Value
  | .nat x,.nat y,.nat m => Scalar.power x y m
  | _,_,_ => .stuck `expectedNat

theorem NatCode.powMod {p : Program} {Γ : List Slot} {i : Nat} {s : Power.Shape}
    {x y z : Code} {a b d : Expr} {c : Context}
    (law : Power.Laws c s) (link : StrictLink p i Power.prim)
    (base : NatCode c p Γ x a .nat) (exp : NatCode c p Γ y b .nat) (modulus : NatCode c p Γ z d .nat) :
    NatCode c p Γ (.call i #[x,y,z]) (.app (.app (.app (.const ``Nat.powMod []) a) b) d) .nat := by
  apply NatCode.ofSucc
  intro env ρ limit bindings fuel store valid
  refine Realizes.strictTernary valid link
    (fun _ h => Realizes.demandOfEval (ty := .nat) h (base.ready limit bindings))
    (fun _ h => Realizes.demandOfEval (ty := .nat) h (exp.ready limit bindings))
    (fun _ h => Realizes.demandOfEval (ty := .nat) h (modulus.ready limit bindings)) ?_
  intro v u w s₀ s₁ s₂ hv hu hw
  rcases hv with ⟨x, ev, sx, hx⟩ | ⟨why,ev⟩
  case inr =>
    change v = .stuck why at ev
    subst v
    exact .inr ⟨_,rfl⟩
  change v = .nat x at ev
  subst v
  rcases hu with ⟨y, eu, sy, hy⟩ | ⟨why,eu⟩
  case inr =>
    change u = .stuck why at eu
    subst u
    exact .inr ⟨_,rfl⟩
  change u = .nat y at eu
  subst u
  rcases hw with ⟨m, ew, sm, hm⟩ | ⟨why,ew⟩
  case inr =>
    change w = .stuck why at ew
    subst w
    exact .inr ⟨_,rfl⟩
  change w = .nat m at ew
  subst w
  change (NatRep c).holds (Scalar.power x y m,s₂) _
  unfold Scalar.power
  split
  · rename_i ok
    have small : Power.Small x y m := ⟨fun _ => sx,sy,sm,fun zero => by
      rw [Scalar.powerOK,ite_eq_left zero] at ok
      exact pow_bounded ok⟩
    exact .inl ⟨_,rfl,small.result,law.sound limit (ρ.read_closed a) (ρ.read_closed b)
      (ρ.read_closed d) small hx hy hm⟩
  · exact .inr ⟨_,rfl⟩

theorem Power.Laws.withProgram {c : Context} {s : Shape} (law : Laws c s) (p : Program) :
    Laws { c with program := some p } s := by
  cases law
  constructor <;> assumption

end Lean.Kernel.VM.Refinement
