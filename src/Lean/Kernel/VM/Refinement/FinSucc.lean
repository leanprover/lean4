/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.Wrapper
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

/-! Check the increment and the bound proof constructed by Fin.succ. -/

namespace Lean.Kernel.VM.Refinement.FinSucc
open Lean Derive
open Soundness (Closed slots slots_closed fill run_ok)
abbrev finTy := ScalarType.wrap Wrapper.fin .nat

def fin : Assumption := ⟨.call 4 [],``Fin.mk,[.hole 5,.hole 6]⟩

def root : Pattern := .app (.app (.const ``Fin.succ 0) (.hole 0)) (.hole 4)

def Rules (c : Context) :=
  ∃ x h : Pattern, Derive.run c.env c.limit [fin] root = some (.ctor ``Fin.mk [x,h]) ∧
    x.bounded 0 ∧ h.bounded 0 ∧ Derive.run c.env c.limit [] x = some (.inc (.hole 5))

def check (c : Context) : Option (PLift (Rules c)) := do
  match eq : Derive.run c.env c.limit [fin] root with
  | some (.ctor ``Fin.mk [x,h]) =>
    if ok : x.bounded 0 ∧ h.bounded 0 ∧ Derive.run c.env c.limit [] x = some (.inc (.hole 5)) then
      return ⟨x,h,eq,ok⟩
    else none
  | _ => none

def op (_ : Value) : Value → Value
  | .nat x => Scalar.num (x+1)
  | _ => .stuck `Fin.succ

theorem ok {c : Context} {s : Store} {n a : Spec.Term} {v w : Value}
    (rules : Rules c) (limit : EnoughBytes c) (cn : Closed n) (ca : Closed a)
    (arg : (finTy.rep c).holds (w,s) a) :
    (finTy.rep c).holds (binaryResult op v w,s) (.app (.app (.const ``Fin.succ 0) n) a) := by
  rcases arg with ⟨i,fs,ret,shape,value⟩ | ⟨r,dead⟩
  · obtain ⟨ci,pr,rfl,cp⟩ := shape.index rfl
    rcases value with ⟨k,eq,_,value⟩ | ⟨r,dead⟩
    · change w = .nat k at eq
      subst w
      unfold binaryResult
      split
      · exact finTy.stuck _ _ _ _
      simp only [op,Scalar.num]
      split
      · rename_i small
        obtain ⟨x,h,out,bx,bh,inc⟩ := rules
        let σ := slots n n n n a i pr
        have cl : ∀ j, Closed (σ j) := slots_closed cn cn cn cn ca ci cp
        refine .inl ⟨fill σ x,[fill σ h], ?_,
          .mkFin (Soundness.fill_closed cl bx) (Soundness.fill_closed cl bh),.inl ⟨_,rfl,small,?_⟩⟩
        · exact .of_gives (run_ok (ctx := c.model) cl (by
            intro z hz
            obtain rfl := List.mem_singleton.mp hz
            exact ⟨_,ret.gives,fun _ => rfl⟩) out ⟨0,fun _ _ => rfl⟩)
        · obtain ⟨fuel,run⟩ := value.eventually
          refine .of_gives (run_ok cl (by simp [Soundness.holds]) inc ⟨fuel,fun m hm => ?_⟩)
          simp [Soundness.job,Soundness.call,fill,σ,slots,run m hm,numeral_ok limit small]
      · exact finTy.stuck _ _ _ _
    · change w = .stuck r at dead
      subst w
      cases v <;> exact finTy.stuck _ _ _ _
  · change w = .stuck r at dead
    subst w
    cases v <;> exact finTy.stuck _ _ _ _

theorem code {c : Context} {p : Program} {Γ : List Slot} {i : Nat}
    {x y : Code} {n a : Expr} {ty : ScalarType}
    (rules : Rules c) (bound : i < p.decls.size)
    (impl : Implements p.decls[i]!.op (.binary op))
    (index : NatCode c p Γ x n ty) (arg : NatCode c p Γ y a finTy) :
    NatCode c p Γ (.call i #[x,y]) (.app (.app (.const ``Fin.succ []) n) a) finTy := by
  apply NatCode.ofSucc
  intro env ρ limit bindings d s valid
  refine Realizes.binaryPrim valid bound impl
    (fun _ h => Realizes.demandOfEval (ty := ty) h (index.ready limit bindings))
    (fun _ h => Realizes.demandOfEval (ty := finTy) h (arg.ready limit bindings)) ?_
  intro v u s₁ s₂ _ hu
  exact ok rules limit (ρ.read_closed n) (ρ.read_closed a) hu

end Lean.Kernel.VM.Refinement.FinSucc
