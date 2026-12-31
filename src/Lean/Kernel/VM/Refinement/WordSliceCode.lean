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
import all Lean.Kernel.VM.Refinement.ArrayCode
import all Lean.Kernel.VM.Refinement.General
import all Lean.Kernel.VM.Refinement.StrictCall
import all Lean.Kernel.VM.Refinement.ArrayEdit

/-! Validate the three live operands of a word slice or concatenation. -/
namespace Lean.Kernel.VM.Refinement.Word.Slice
open Lean
open Soundness (Closed slots slots_closed fill)

variable {c : Context} {pr : Program} {Γ : List Slot} {i : Nat} {x y z : Code}
  {w a b d : Expr} {n : Name}

theorem shape {s : Store} {v : Value} {t : Spec.Term}
    (h : (ty.rep c).holds (v,s) t) : (∃ x, v = .nat x) ∨ ∃ e, v = .stuck e := by
  rcases h with ⟨_,_,_,_,⟨_,_,_,_,⟨x,eq,_⟩|bad⟩|bad⟩|bad
  · exact .inl ⟨x,eq⟩
  all_goals exact .inr bad

def negate : Value → Value → Value
  | .nat n,.nat x => if n ≤ Scalar.maxBits then Scalar.bits n ((1 <<< n)-x) else .stuck `scalarLimit
  | _,_ => .stuck `expectedNat

theorem negCode (ok : checkNeg c)
    (bound : i < pr.decls.size) (impl : Implements pr.decls[i]!.op (.binary negate))
    (len : NatCode c pr Γ x w .nat) (arg : NatCode c pr Γ y a ty) :
    NatCode c pr Γ (.call i #[x,y]) (.app (.app (.const ``BitVec.neg []) w) a) ty := by
  apply NatCode.ofSucc
  intro env ρ limit bindings fuel s valid
  refine Realizes.binaryPrim valid bound impl
    (fun _ h => Realizes.demandOfEval (ty := .nat) h (len.ready limit bindings))
    (fun _ h => Realizes.demandOfEval (ty := ty) h (arg.ready limit bindings)) ?_
  intro u v s₁ s₂ hu hv
  rcases hu with ⟨n,eq,_,hw⟩|⟨why,eq⟩
  · change u = .nat n at eq
    subst u
    rcases shape hv with ⟨x,rfl⟩|⟨_,rfl⟩
    · change (ty.rep c).holds (negate (.nat n) (.nat x),s₂) _
      rw [negate]
      split
      · have ca := ρ.read_closed a
        exact neg_ok ok limit (slots_closed (ρ.read_closed w) ca ca ca ca ca ca) ‹_› hw hv
      · exact ty.stuck _ _ _ _
    · exact ty.stuck _ _ _ _
  · change u = .stuck why at eq
    subst u
    exact ty.stuck _ _ _ _

def Rule (c : Context) (n : Name) (mid : ScalarType) :=
  ∀ {σ : Nat → Spec.Term} {v u t : Value} {s : Store} {f : Prim}, builtin? n = some f →
    EnoughBytes c → (∀ i, Closed (σ i)) →
    (NatRep c).holds (v,s) (σ 1) → (mid.rep c).holds (u,s) (σ 2) →
    (ty.rep c).holds (t,s) (σ 3) →
    (ty.rep c).holds (f.run #[.erased,v,u,t],s) (fill σ (input n))

theorem code {mid : ScalarType} (ok : Rule c n mid) (link : GeneralLink pr i n 4)
    (lhs : NatCode c pr Γ x a .nat) (rhs : NatCode c pr Γ y b mid)
    (arg : NatCode c pr Γ z d ty) :
    NatCode c pr Γ (.call i #[.erased,x,y,z]) (.app (.app (.app (.app (.const n []) w) a) b) d) ty := by
  apply NatCode.call
  intro env ρ limit bindings fuel s valid
  apply Realizes.strictCall link
  refine Arguments.erased c valid .empty ?_
  intro _ valid strict
  refine Arguments.scalar (lhs.ready limit bindings) valid strict ?_
  intro v _ valid strict hv
  refine Arguments.scalar (rhs.ready limit bindings) valid strict ?_
  intro u _ valid strict hu
  refine Arguments.scalar (arg.ready limit bindings) valid strict ?_
  intro t s valid strict ht
  refine .nil ⟨rfl, strict, valid, ?_⟩
  intro f hf
  have cw := ρ.read_closed w
  exact ok hf limit (slots_closed cw (ρ.read_closed a) (ρ.read_closed b) (ρ.read_closed d) cw cw cw)
    (ScalarType.restate (ty := .nat) hv s) (ScalarType.restate hu s) ht

def fixed (name : Name) (op : Prim) (lo width : Nat) : Prim :=
  if name == ``BitVec.extractLsb' && width ≤ Scalar.maxBits then
    let mask := (1 <<< width) - 1
    .unary fun v => match v with
      | .nat x => .nat ((x >>> lo) &&& mask)
      | _ => .stuck `BitVec.extractLsb'
  else
    let a := Value.nat lo
    let b := Value.nat width
    .unary fun t => op.run #[.erased,a,b,t]

theorem fixed_eq {op : Prim} (h : builtin? n = some op) (i k : Nat) :
    fixed n op i k = .unary (fun t => op.run #[.erased,.nat i,.nat k,t]) := by
  unfold fixed
  split
  · rename_i ok
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_iff] at ok
    obtain ⟨rfl,bound⟩ := ok
    apply congrArg Prim.unary
    funext t
    cases t <;> try (rw [ArrayEdit.linked (v := .stuck `BitVec.extractLsb') h rfl])
    rename_i x
    rw [ArrayEdit.linked (v := Scalar.bits k (x >>> i)) h rfl]
    simp [Scalar.bits,bound,Nat.shiftLeft_eq]
  · rfl

theorem fixedCode {mid : ScalarType} {op : Prim} {m k : Nat}
    (ok : Rule c n mid) (impl : builtin? n = some op)
    (bound : i < pr.decls.size) (entry : Implements pr.decls[i]!.op (fixed n op m k))
    (lhs : NatCode c pr Γ (.lit (.natVal m)) a .nat)
    (rhs : NatCode c pr Γ (.lit (.natVal k)) b mid) (arg : NatCode c pr Γ z d ty) :
    NatCode c pr Γ (.call i #[z]) (.app (.app (.app (.app (.const n []) w) a) b) d) ty := by
  rw [fixed_eq impl] at entry
  apply NatCode.ofSucc
  intro env ρ limit bindings fuel s valid
  refine Realizes.unaryPrim (f := fun t => op.run #[.erased,.nat m,.nat k,t]) valid bound entry
    (fun _ h => Realizes.demandOfEval (ty := ty) h (arg.ready limit bindings)) ?_
  intro v t hv
  unfold unaryResult
  split
  · exact ty.stuck _ _ _ _
  · have cw := ρ.read_closed w
    exact ok impl limit (slots_closed cw (ρ.read_closed a) (ρ.read_closed b) (ρ.read_closed d) cw cw cw)
      (lhs.literalAt limit bindings t) (rhs.literalAt limit bindings t) hv

theorem sliceRule (ok : checkSlice c) : Rule c ``BitVec.extractLsb' .nat := by
  intro σ v u t s f link limit cl hv hu ht
  rcases hv with ⟨i,eq,_,idx⟩ | ⟨why,eq⟩
  · change v = .nat i at eq
    subst v
    rcases hu with ⟨n,eq,_,len⟩ | ⟨why,eq⟩
    · change u = .nat n at eq
      subst u
      rcases shape ht with ⟨x,rfl⟩ | ⟨_,rfl⟩
      · rw [ArrayEdit.linked (v := Scalar.bits n (x >>> i)) link rfl]
        exact slice_ok ok limit cl idx len ht
      · exact .inr ⟨``BitVec.extractLsb', ArrayEdit.linked link rfl⟩
    · change u = .stuck why at eq
      subst u
      exact .inr ⟨``BitVec.extractLsb', ArrayEdit.linked link rfl⟩
  · change v = .stuck why at eq
    subst v
    exact .inr ⟨``BitVec.extractLsb', ArrayEdit.linked link rfl⟩

theorem joinRule (ok : checkJoin c) : Rule c ``BitVec.append ty := by
  intro σ v u t s f link limit cl hv hu ht
  rcases hv with ⟨n,eq,_,len⟩ | ⟨why,eq⟩
  · change v = .nat n at eq
    subst v
    rcases shape hu with ⟨x,rfl⟩ | ⟨_,rfl⟩
    · rcases shape ht with ⟨y,rfl⟩ | ⟨_,rfl⟩
      · rw [ArrayEdit.linked (v := if n ≤ Scalar.maxBits then Scalar.num ((x <<< n) ||| y)
            else .stuck `scalarLimit) link rfl]
        split
        · exact join_ok ok limit cl ‹_› len hu ht
        · exact ty.stuck _ _ _ _
      · exact .inr ⟨``BitVec.append, ArrayEdit.linked link rfl⟩
    · exact .inr ⟨``BitVec.append, ArrayEdit.linked link rfl⟩
  · change v = .stuck why at eq
    subst v
    exact .inr ⟨``BitVec.append, ArrayEdit.linked link rfl⟩

end Lean.Kernel.VM.Refinement.Word.Slice
