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
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Refinement.WordArithmetic
import all Lean.Kernel.VM.Refinement.Wrapper
import all Lean.Kernel.VM.Refinement.Strict
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Refinement.Signed
import all Lean.Kernel.VM.Refinement.SignedShift

/-! Connect signed shifts and extension to strict calls with a checked source width. -/
namespace Lean.Kernel.VM.Refinement.Word.SignedShift
open Lean
open Soundness (Closed slots_closed)

def convert : Value → Value → Value
  | .nat n,.int k => Scalar.fromInt n k
  | _,_ => .stuck ``BitVec.ofInt

def prim (extend : Bool) : Value → Value → Value → Value
  | .nat n,.nat x,.nat y =>
    if n ≤ Scalar.maxBits then
      if extend then Scalar.fromInt x (Scalar.signed n y)
      else Scalar.fromInt n (Scalar.signed n x >>> y)
    else .stuck `scalarLimit
  | _,_,_ => .stuck `expectedNat

def name (extend : Bool) := if extend then ``BitVec.signExtend else ``BitVec.sshiftRight

variable {c : Context} {pr : Program} {Γ : List Slot} {i : Nat} {x y z : Code}
  {w a b : Expr} {extend : Bool} {p : Derive.Pattern}

open Derive Unsigned

def fixed? (n : Name) : Option {w : Width // builtin? n = some (Scalar.intUnary (Scalar.fromInt w.bits))} :=
  match n with
  | ``Int8.ofInt => some ⟨⟨[⟨``Int8,``Int8.ofUInt8⟩,⟨``UInt8,``UInt8.ofBitVec⟩],8⟩,rfl⟩
  | ``Int16.ofInt => some ⟨⟨[⟨``Int16,``Int16.ofUInt16⟩,⟨``UInt16,``UInt16.ofBitVec⟩],16⟩,rfl⟩
  | ``Int32.ofInt => some ⟨⟨[⟨``Int32,``Int32.ofUInt32⟩,⟨``UInt32,``UInt32.ofBitVec⟩],32⟩,rfl⟩
  | ``Int64.ofInt => some ⟨⟨[⟨``Int64,``Int64.ofUInt64⟩,⟨``UInt64,``UInt64.ofBitVec⟩],64⟩,rfl⟩
  | _ => none

def fixedShape (c : Context) (w : Width) (src arg : Pattern) : Bool := Id.run do
  let some (.app (.app (.const ``BitVec.ofInt 0) k) x) :=
      Wrapper.extract c w.wrappers src | return false
  return decide (x = arg) && k.bounded 0 &&
    decide (Derive.run c.env c.limit [] k = some (.num w.bits))

def fixedOp (n : Nat) : Value → Value
  | .int k => Scalar.fromInt n k
  | _ => .stuck `expectedInt

theorem fixedValue {w : Width} {e : Expr} {v : Value} {t : Store} (ok : Valid c p)
    (shape : fixedShape c w (operator 0 e) (operator 0 a)) (limit : EnoughBytes c)
    (ρ : Locals) (hv : (IntRep c).holds (v,t) (ρ.read a)) :
    (w.ty.rep c).holds (fixedOp w.bits v,t) (ρ.read e) := by
  rcases hv with ⟨j,eq,h⟩|⟨why,eq⟩
  · change v = .int j at eq
    subst v
    simp only [fixedShape,Id.run,pure] at shape
    split at shape <;> try contradiction
    rename_i k y link
    simp only [Bool.and_eq_true,decide_eq_true_eq] at shape
    obtain ⟨⟨rfl,b⟩,width⟩ := shape
    have cl := holeValues_closed ρ a e
    have size : Returns c (Soundness.fill (holeValues ρ a e) k) [] (.nat w.bits) :=
      .of_gives (Soundness.run_ok (ctx := c.model) cl (by simp [Soundness.holds]) width ⟨0,fun _ _ => rfl⟩)
    have input : (IntRep c).holds (.int j,t) (Soundness.fill (holeValues ρ a e) (operator 0 a)) := by
      rw [operator_fill]
      exact .inl ⟨j,rfl,h⟩
    have out := ok.convert limit (Soundness.fill_closed cl b)
      (by rw [operator_fill]; exact ρ.read_closed _) size input
    rw [Width.rep, Width.layers, Wrapper.stack, List.foldr_append]
    have res := Wrapper.pack (P := Word.ty.rep c) link cl out
    rw [operator_fill] at res
    exact res
  · change v = .stuck why at eq
    subst v
    exact w.ty.stuck _ _ _ _

theorem fixedCode {w : Width} {e : Expr} (ok : Valid c p)
    (shape : fixedShape c w (operator 0 e) (operator 0 a))
    (bound : i < pr.decls.size)
    (impl : Implements pr.decls[i]!.op (Scalar.intUnary (Scalar.fromInt w.bits)))
    (src : NatCode c pr Γ x a .int) : NatCode c pr Γ (.call i #[x]) e w.ty := by
  apply NatCode.ofSucc
  intro env ρ limit bindings fuel s valid
  refine Realizes.unaryPrim valid bound impl
    (fun _ h => Realizes.demandOfEval (ty := .int) h (src.ready limit bindings)) ?_
  intro v t hv
  have res := fixedValue ok shape limit ρ hv
  cases v <;> first | exact res | exact w.ty.stuck _ _ _ _

theorem convertCode (ok : Valid c p)
    (bound : i < pr.decls.size) (impl : Implements pr.decls[i]!.op (.binary convert))
    (len : NatCode c pr Γ x w .nat) (arg : NatCode c pr Γ y a .int) :
    NatCode c pr Γ (.call i #[x,y]) (.app (.app (.const ``BitVec.ofInt []) w) a) ty := by
  apply NatCode.ofSucc
  intro env ρ limit bindings fuel s valid
  refine Realizes.binaryPrim valid bound impl
    (fun _ h => Realizes.demandOfEval (ty := .nat) h (len.ready limit bindings))
    (fun _ h => Realizes.demandOfEval (ty := .int) h (arg.ready limit bindings)) ?_
  intro u v s₁ s₂ hu hv
  rcases hu with ⟨n,eq,_,hw⟩|⟨why,eq⟩
  · change u = .nat n at eq
    subst u
    rcases hv with ⟨k,eq,h⟩|⟨why,eq⟩
    · change v = .int k at eq
      subst v
      exact ok.convert limit (ρ.read_closed w) (ρ.read_closed a) hw (.inl ⟨k,rfl,h⟩)
    · change v = .stuck why at eq
      subst v
      exact ty.stuck _ _ _ _
  · change u = .stuck why at eq
    subst u
    exact ty.stuck _ _ _ _

def left (extend : Bool) := if extend then ScalarType.nat else ty
def second (extend : Bool) := if extend then ty else ScalarType.nat

theorem Rules.result {n : Nat} {width a b : Spec.Term} {v t : Value} {s : Store}
    (ok : Rules c p) (limit : EnoughBytes c)
    (cw : Closed width) (ca : Closed a) (cb : Closed b)
    (hw : Returns c width [] (.nat n))
    (hv : ((left extend).rep c).holds (v,s) a)
    (ht : ((second extend).rep c).holds (t,s) b) :
    (ty.rep c).holds (binaryResult (prim extend (.nat n)) v t,s)
      (.app (bin (name extend) width a) b) := by
  cases extend
  · rcases ht with ⟨i,eq,_,count⟩ | ⟨why,eq⟩
    · change t = .nat i at eq
      subst t
      by_cases dead : ∃ e, v = .stuck e
      · obtain ⟨_,rfl⟩ := dead
        exact ty.stuck _ _ _ _
      obtain ⟨x,rfl,_,_⟩ := Unsigned.projectLayers ok.signed.read
        (slots_closed cw ca ca ca ca ca ca) hv (fun why h => dead ⟨why,h⟩)
      change (ty.rep c).holds (prim false (.nat n) (.nat x) (.nat i),s) _
      rw [prim]
      split
      · exact (ok.eval limit ‹_› cw ca cb hw count hv).2
      · exact ty.stuck _ _ _ _
    · change t = .stuck why at eq
      subst t
      cases v <;> exact ty.stuck _ _ _ _
  · rcases hv with ⟨i,eq,_,count⟩ | ⟨why,eq⟩
    · change v = .nat i at eq
      subst v
      by_cases dead : ∃ e, t = .stuck e
      · obtain ⟨_,rfl⟩ := dead
        exact ty.stuck _ _ _ _
      obtain ⟨x,rfl,_,_⟩ := Unsigned.projectLayers ok.signed.read
        (slots_closed cw cb cb cb cb cb cb) ht (fun why h => dead ⟨why,h⟩)
      change (ty.rep c).holds (prim true (.nat n) (.nat i) (.nat x),s) _
      rw [prim]
      split
      · exact (ok.eval limit ‹_› cw cb ca hw count ht).1
      · exact ty.stuck _ _ _ _
    · change v = .stuck why at eq
      subst v
      exact ty.stuck _ _ _ _

theorem code (ok : Rules c p) (link : StrictLink pr i (prim extend))
    (len : NatCode c pr Γ x w .nat) (lhs : NatCode c pr Γ y a (left extend))
    (rhs : NatCode c pr Γ z b (second extend)) :
    NatCode c pr Γ (.call i #[x,y,z]) (.app (.app (.app (.const (name extend) []) w) a) b) ty := by
  apply NatCode.ofSucc
  intro env ρ limit bindings fuel s valid
  refine Realizes.strictTernary valid link
    (fun _ h => Realizes.demandOfEval (ty := .nat) h (len.ready limit bindings))
    (fun _ h => Realizes.demandOfEval (ty := left extend) h (lhs.ready limit bindings))
    (fun _ h => Realizes.demandOfEval (ty := second extend) h (rhs.ready limit bindings)) ?_
  intro u v t s₁ s₂ s₃ hu hv ht
  rcases hu with ⟨n,eq,_,hw⟩|⟨why,eq⟩
  · change u = .nat n at eq
    subst u
    exact ok.result (extend := extend) limit (ρ.read_closed w) (ρ.read_closed a) (ρ.read_closed b) hw
      (ScalarType.restate hv s₃) ht
  · change u = .stuck why at eq
    subst u
    exact ty.stuck _ _ _ _

end Lean.Kernel.VM.Refinement.Word.SignedShift
