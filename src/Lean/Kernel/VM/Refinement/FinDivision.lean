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
import all Lean.Kernel.VM.Refinement.Ternary
import all Lean.Kernel.VM.Refinement.Wrapper
import all Lean.Kernel.VM.Refinement.WordArithmetic
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

/-! Division and remainder on Fin match on the constructor fields. Fin.modn takes a Nat divisor. -/

namespace Lean.Kernel.VM.Refinement.FinDivision
open Lean Derive Wrapper Unsigned
open Soundness (Closed slots slots_closed fill run_ok)

abbrev ty := ScalarType.wrap fin .nat

def input (wrapped : Bool) : ScalarType := if wrapped then ty else .nat

def ofKey (name : Name) : Option {x : Plain × Bool //
    builtin? name = some (.ternary 6 (fun _ => x.1.apply))} :=
  match name with
  | ``Fin.div => some ⟨(.div,true),rfl⟩
  | ``Fin.mod => some ⟨(.mod,true),rfl⟩
  | ``Fin.modn => some ⟨(.mod,false),rfl⟩
  | _ => none

def source (n : Name) : Pattern :=
  .app (.app (.app (.const n 0) (.hole 6)) (.hole 0)) (.hole 1)

def facts (wrapped : Bool) : Case :=
  ⟨.call 0 [],``Fin.mk,[.hole 2,.hole 3]⟩ ::
    if wrapped then [⟨.call 1 [],``Fin.mk,[.hole 4,.hole 5]⟩] else []

def Rules (c : Context) (name : Name) (op : Plain) (wrapped : Bool) :=
  ∃ x h : Pattern, Derive.run c.env c.limit (facts wrapped) (source name) = some (.ctor ``Fin.mk [x,h]) ∧
    x.bounded 0 ∧ h.bounded 0 ∧ Derive.run c.env c.limit [] x =
      some (.op op.name [.hole 2, .hole (if wrapped then 4 else 1)])

def check (c : Context) (name : Name) (op : Plain) (wrapped : Bool) :
    Option (PLift (Rules c name op wrapped)) := do
  match eq : Derive.run c.env c.limit (facts wrapped) (source name) with
  | some (.ctor ``Fin.mk [x,h]) =>
    if ok : x.bounded 0 ∧ h.bounded 0 ∧ Derive.run c.env c.limit [] x =
        some (.op op.name [.hole 2, .hole (if wrapped then 4 else 1)]) then
      return ⟨x,h,eq,ok⟩
    else none
  | _ => none

variable {c : Context} {name : Name} {op : Plain} {wrapped : Bool}

theorem read {v : Value} {s : Store} {a : Spec.Term}
    (live : ∀ r, v ≠ .stuck r) (cl : Closed a) (arg : ((input wrapped).rep c).holds (v,s) a) :
    ∃ x h i, Closed x ∧ Closed h ∧ v = .nat i ∧ Scalar.bounded i ∧ Returns c x [] (.nat i) ∧
      (if wrapped then Returns c a [] (.ctor ``Fin.mk [x,h]) else x = a) := by
  cases wrapped with
  | false =>
    obtain ⟨i,rfl,small,ret⟩ := arg.resolve_right (fun ⟨r,hr⟩ => live r hr)
    exact ⟨a,a,i,cl,cl,rfl,small,ret,rfl⟩
  | true =>
    obtain ⟨x,fs,ret,shape,payload⟩ := arg.resolve_right (fun ⟨r,hr⟩ => live r hr)
    obtain ⟨cx,h,rfl,ch⟩ := shape.index rfl
    obtain ⟨i,rfl,small,val⟩ := payload.resolve_right (fun ⟨r,hr⟩ => live r hr)
    exact ⟨x,h,i,cx,ch,rfl,small,val,ret⟩

theorem code {p : Program} {Γ : List Slot} {i : Nat} {n a b : Expr} {x y : Code}
    (ok : Rules c name op wrapped) (link : TernaryLink p i op.apply)
    (lhs : NatCode c p Γ x a ty) (rhs : NatCode c p Γ y b (input wrapped)) :
    NatCode c p Γ (.call i #[.erased,x,y]) (.app (.app (.app (.const name []) n) a) b) ty := by
  apply NatCode.ofSucc
  intro env ρ limit bindings fuel s valid
  refine Realizes.typeBinary valid link
    (fun _ h => Realizes.demandOfEval (ty := ty) h (lhs.ready limit bindings))
    (fun _ h => Realizes.demandOfEval (ty := input wrapped) h (rhs.ready limit bindings)) ?_
  intro v u s₁ s₂ hv hu
  by_cases dead : ∃ r, v = .stuck r
  · obtain ⟨_,rfl⟩ := dead
    exact ty.stuck _ _ _ _
  by_cases dead' : ∃ r, u = .stuck r
  · obtain ⟨_,rfl⟩ := dead'
    cases v <;> exact ty.stuck _ _ _ _
  obtain ⟨l,h,j,cl,ch,rfl,sj,hj,left⟩ := read (wrapped := true)
    (fun r hr => dead ⟨r,hr⟩) (ρ.read_closed a) hv
  obtain ⟨r,k,t,cr,ck,rfl,st,ht,right⟩ := read
    (fun r hr => dead' ⟨r,hr⟩) (ρ.read_closed b) hu
  let σ := slots (ρ.read a) (ρ.read b) l h r k (ρ.read n)
  have closed : ∀ i, Closed (σ i) := slots_closed (ρ.read_closed a) (ρ.read_closed b)
    cl ch cr ck (ρ.read_closed n)
  obtain ⟨z,f,ctor,cz,cf,opEq⟩ := ok
  have hold : Soundness.holds c.model σ (facts wrapped) := by
    intro obs mem
    cases wrapped <;> simp only [facts, Bool.false_eq_true, ite_true, ite_false, List.mem_cons,
      List.not_mem_nil, or_false] at mem
    · subst obs
      exact ⟨_,left.gives,fun _ => rfl⟩
    · rcases mem with rfl | rfl
      · exact ⟨_,left.gives,fun _ => rfl⟩
      · exact ⟨_,right.gives,fun _ => rfl⟩
  refine .inl ⟨fill σ z,[fill σ f],.of_gives
    (run_ok (ctx := c.model) closed hold ctor ⟨0,fun _ _ => rfl⟩),
    .mkFin (Soundness.fill_closed closed cz) (Soundness.fill_closed closed cf),
    .inl ⟨op.fn j t,rfl,op.bound sj st,?_⟩⟩
  have ret : Returns c (bin op.name l r) [] (.nat (op.fn j t)) :=
    .binary (op := fun a b => Spec.numeral c.limit (op.fn a b)) (by cases op <;> rfl)
      hj ht (numeral_ok limit (op.bound sj st))
  apply Returns.of_gives
  apply run_ok (ctx := c.model) closed (by simp [Soundness.holds]) opEq
  have rb : σ (if wrapped then 4 else 1) = r := by
    cases wrapped
    · exact right.symm
    · rfl
  simp only [Soundness.job,List.map,fill,rb]
  exact ret.unapp.unapp.gives

end Lean.Kernel.VM.Refinement.FinDivision
