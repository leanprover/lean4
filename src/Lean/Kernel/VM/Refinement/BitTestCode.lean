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

/-! Validate the erased width of low-bit reads and the explicit width of high-bit reads. -/
namespace Lean.Kernel.VM.Refinement.Word.BitTest
open Lean
open Soundness (Closed slots slots_closed fill holds)

variable {c : Context} {pr : Program} {Γ : List Slot} {i : Nat} {x y z : Code}
  {w a b : Expr} {f : Bool}

theorem shape {s : Store} {v : Value} {t : Spec.Term}
    (h : ((idxTy f).rep c).holds (v,s) t) : (∃ x, v = .nat x) ∨ ∃ e, v = .stuck e := by
  cases f
  · rcases h with ⟨x,eq,_⟩|bad
    · exact .inl ⟨x,eq⟩
    · exact .inr bad
  · rcases h with ⟨_,_,_,_,⟨x,eq,_⟩|bad⟩|bad
    · exact .inl ⟨x,eq⟩
    all_goals exact .inr bad

def lsb : Value → Value → Value
  | .nat x, .nat i => .bool (x.testBit i)
  | _, _ => .stuck `expectedNat

def msb (f : Bool) : Value → Value → Value → Value
  | .nat w, .nat x, .nat i => .bool (get f w x i)
  | _, _, _ => .stuck `expectedNat

def signBit : Value → Value → Value
  | .nat w, .nat x => .bool (w != 0 && x.testBit (w-1))
  | _, _ => .stuck `expectedNat

theorem lowCode (ok : checkLow c f) (link : TernaryLink pr i lsb)
    (arg : NatCode c pr Γ y a ty) (idx : NatCode c pr Γ z b (idxTy f)) :
    NatCode c pr Γ (.call i #[.erased,y,z]) (.app (.app (.app (.const (low f) []) w) a) b) .bool := by
  apply NatCode.ofSucc
  intro env ρ limit bindings fuel s valid
  refine Realizes.typeBinary valid link
    (fun _ h => Realizes.demandOfEval (ty := ty) h (arg.ready limit bindings))
    (fun _ h => Realizes.demandOfEval (ty := idxTy f) h (idx.ready limit bindings)) ?_
  intro v t s₁ s₂ hv ht
  rcases Slice.shape hv with ⟨m,rfl⟩|⟨_,rfl⟩
  · rcases shape ht with ⟨j,rfl⟩|⟨_,rfl⟩
    · have h := ρ.read_closed w
      have cl := slots_closed h (ρ.read_closed a) (ρ.read_closed b) h h h h
      exact .inl ⟨m.testBit j,rfl,bit_ok ok limit cl (by simp [holds]) (readWord cl hv) (readIndex cl ht)⟩
    · exact ScalarType.bool.stuck _ _ _ _
  · exact ScalarType.bool.stuck _ _ _ _

theorem highCode (ok : checkHigh c f) (link : StrictLink pr i (msb f))
    (len : NatCode c pr Γ x w .nat) (arg : NatCode c pr Γ y a ty) (idx : NatCode c pr Γ z b (idxTy f)) :
    NatCode c pr Γ (.call i #[x,y,z]) (.app (.app (.app (.const (high f) []) w) a) b) .bool := by
  apply NatCode.ofSucc
  intro env ρ limit bindings fuel s valid
  refine Realizes.strictTernary valid link
    (fun _ h => Realizes.demandOfEval (ty := .nat) h (len.ready limit bindings))
    (fun _ h => Realizes.demandOfEval (ty := ty) h (arg.ready limit bindings))
    (fun _ h => Realizes.demandOfEval (ty := idxTy f) h (idx.ready limit bindings)) ?_
  intro u v t s₁ s₂ s₃ hu hv ht
  rcases hu with ⟨n,eq,fit,len⟩|⟨why,eq⟩
  · change u = .nat n at eq
    subst u
    rcases Slice.shape hv with ⟨m,rfl⟩|⟨_,rfl⟩
    · rcases shape ht with ⟨j,rfl⟩|⟨_,rfl⟩
      · have h := ρ.read_closed w
        have cl := slots_closed h (ρ.read_closed a) (ρ.read_closed b) h h h h
        exact .inl ⟨get f n m j,rfl,high_ok ok limit cl fit len (ScalarType.restate hv s₃) ht⟩
      · exact ScalarType.bool.stuck _ _ _ _
    · exact ScalarType.bool.stuck _ _ _ _
  · change u = .stuck why at eq
    subst u
    exact ScalarType.bool.stuck _ _ _ _

theorem testCode (ok : test c) (bound : i < pr.decls.size)
    (impl : Implements pr.decls[i]!.op (.binary lsb))
    (arg : NatCode c pr Γ x a .nat) (idx : NatCode c pr Γ y b .nat) :
    NatCode c pr Γ (.call i #[x,y]) (.app (.app (.const ``Nat.testBit []) a) b) .bool := by
  apply NatCode.ofSucc
  intro env ρ limit bindings fuel s valid
  refine Realizes.binaryPrim valid bound impl
    (fun _ h => Realizes.demandOfEval (ty := .nat) h (arg.ready limit bindings))
    (fun _ h => Realizes.demandOfEval (ty := .nat) h (idx.ready limit bindings)) ?_
  intro u v s₁ s₂ hu hv
  rcases hu with ⟨m,eq,fit,val⟩|⟨why,eq⟩
  · change u = .nat m at eq
    subst u
    rcases hv with ⟨j,eq,small,index⟩|⟨why,eq⟩
    · change v = .nat j at eq
      subst v
      have h := ρ.read_closed a
      have cl := slots_closed h (ρ.read_closed b) h h h h h
      exact .inl ⟨m.testBit j,rfl,bit_ok ok limit cl (by simp [holds]) (readSlot fit val) (readSlot small index)⟩
    · change v = .stuck why at eq
      subst v
      exact ScalarType.bool.stuck _ _ _ _
  · change u = .stuck why at eq
    subst u
    exact ScalarType.bool.stuck _ _ _ _

theorem signCode (ok : sign c) (bound : i < pr.decls.size)
    (impl : Implements pr.decls[i]!.op (.binary signBit))
    (len : NatCode c pr Γ x w .nat) (arg : NatCode c pr Γ y a ty) :
    NatCode c pr Γ (.call i #[x,y]) (.app (.app (.const ``BitVec.msb []) w) a) .bool := by
  apply NatCode.ofSucc
  intro env ρ limit bindings fuel s valid
  refine Realizes.binaryPrim valid bound impl
    (fun _ h => Realizes.demandOfEval (ty := .nat) h (len.ready limit bindings))
    (fun _ h => Realizes.demandOfEval (ty := ty) h (arg.ready limit bindings)) ?_
  intro u v s₁ s₂ hu hv
  rcases hu with ⟨n,eq,fit,len⟩|⟨why,eq⟩
  · change u = .nat n at eq
    subst u
    rcases Slice.shape hv with ⟨m,rfl⟩|⟨_,rfl⟩
    · have h := ρ.read_closed w
      have cl := slots_closed h (ρ.read_closed a) h h h h h
      refine .inl ⟨n != 0 && m.testBit (n-1),rfl,?_⟩
      rw [show (n != 0) = decide (0 < n) by cases n <;> simp]
      exact guarded_ok ok limit cl fit len (readWord cl hv) (readZero cl)
    · exact ScalarType.bool.stuck _ _ _ _
  · change u = .stuck why at eq
    subst u
    exact ScalarType.bool.stuck _ _ _ _

end Lean.Kernel.VM.Refinement.Word.BitTest
