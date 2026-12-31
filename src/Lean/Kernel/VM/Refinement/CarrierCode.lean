/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Carrier
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.General
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.StrictCall
import all Lean.Kernel.VM.Refinement.Ignored
import all Lean.Kernel.VM.Refinement.Substitution
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.DeriveProofs

/-! Correctness of the retained parameters of a monomorphic type or a nondependent arrow. -/

namespace Lean.Kernel.VM.Refinement.Carrier
open Lean

variable {c : Context} {p : Program} {Γ : List Slot} {i k mask : Nat}
  {e a b : Expr} {xs : Array Code} {x y : Code} {f : Array Value → Value} {n : Name}

def IsType (f : Array Value → Value) :=
  ∀ vs, ∃ n, f #[] = .type (some n) #[] ∧ f vs = .type (some n) vs

theorem IsType.opaqueType (h : IsType f) (vs : Array Value) :
    ∃ n xs, f vs = .type n xs := by
  obtain ⟨_,_,eq⟩ := h vs
  exact ⟨_,_,eq⟩

structure Source (c : Context) (name : Name) (k : Nat) (f : Array Value → Value) : Prop where
  head : ∀ vs, f vs = .type (some name) vs
  primitive : Spec.primitive? c.env c.limit name 0 = none
  lookup : ∃ info, c.env.find? name = some (.inductInfo info) ∧ info.levelParams.length = 0 ∧
    info.numParams + info.numIndices = k

theorem Source.ret {ts : List Spec.Term} (src : Source c n k f) (size : ts.length = k) :
    Returns c (apps (.const n 0) ts) [] (.type (some n) ts) := by
  obtain ⟨info,lookup,arity,count⟩ := src.lookup
  apply (Returns.apps_iff _).mpr
  refine ⟨1,?_⟩
  have levels : (ConstantInfo.inductInfo info).levelParams = [] := List.length_eq_zero_iff.mp arity
  simp [Spec.eval,Spec.step,Spec.constant,src.primitive,lookup,guard,levels,size,count]

theorem constant (decl : ZeroArity p i) (entry : Implements p.decls[i]!.op (.general 0 mask f))
    (src : Source c n 0 f) :
    NatCode c p Γ (.call i #[]) (.const n []) .carrier := by
  constructor
  intro env ρ _ _ d s valid
  refine Realizes.constant valid decl ?_ ScalarType.carrier.independent
  intro _ _ prev
  refine Realizes.invokeGeneral decl.1 entry Strict.empty ?_ prev
  rw [src.head]
  exact Carrier.type (xs := []) (ts := []) (src.ret (ts := []) rfl) .nil

inductive Inputs (c : Context) (p : Program) (Γ : List Slot) : List Code → List Expr → Prop where
  | nil : Inputs c p Γ [] []
  | cons {x e xs es} (hd : NatCode c p Γ x e .carrier) (tl : Inputs c p Γ xs es) :
      Inputs c p Γ (x::xs) (e::es)

theorem inputs {xs : List Code} {es : List Expr} {ρ : Locals} {env vs : Array Value}
    {s : Store} {ts : List Spec.Term} (h : Inputs c p Γ xs es)
    (limit : EnoughBytes c) (slots : Slots c p Γ env ρ) (valid : Produced p s.constants s.memo)
    (strict : Strict vs) (prev : Carriers c vs.toList ts) :
    Arguments p env (fun ws u => ws.size = vs.size + xs.length ∧ Strict ws ∧ Produced p u.constants u.memo ∧
      Carriers c ws.toList (ts ++ es.map ρ.read)) s vs xs := by
  induction h generalizing s vs ts with
  | nil => exact .nil ⟨rfl,strict,valid,by simpa using prev⟩
  | cons hd _ ih =>
    apply Arguments.scalar (hd.ready limit slots) valid strict
    intro v u ok next hv
    have pr := prev.append (.cons hv .nil)
    rw [← Array.toList_push] at pr
    have rest := ih ok next pr
    simp only [Array.size_push,Nat.add_assoc,List.length_cons,List.map_cons,List.append_assoc,
      List.cons_append,List.nil_append] at rest ⊢
    simpa [Nat.add_comm] using rest

theorem app {es : List Expr} (bound : i < p.decls.size) (len : p.decls[i]!.arity = k)
    (entry : Implements p.decls[i]!.op (.general k mask f)) (ne : k ≠ 0)
    (src : Source c n k f) (size : xs.size = k) (arity : es.length = k)
    (form : ∀ ρ : Locals, ρ.read e = apps (.const n 0) (es.map ρ.read))
    (args : Inputs c p Γ xs.toList es) : NatCode c p Γ (.call i xs) e .carrier := by
  apply NatCode.ofSucc
  intro env ρ lim slots d s valid
  rw [form]
  refine Realizes.saturatedGeneral bound len ne entry
    (inputs (s := debit s) args lim slots valid Strict.empty .nil) ?_ ?_
  · intro vs u h
    simpa [size] using h.1
  · intro vs u h k
    refine Realizes.invokeGeneral bound entry h.2.1 ?_ h.2.2.1
    rw [src.head]
    have ok := Carrier.type (xs := vs.toList) (src.ret (by simp [arity])) h.2.2.2
    rw [Array.toArray_toList,List.nil_append] at ok
    exact ok

theorem arrow {name : Name} {bi : BinderInfo} {out : Expr} (bound : i < p.decls.size)
    (entry : Implements p.decls[i]!.op (.binary fun x y => .type none #[x,y]))
    (dep : b.hasLooseBVar 0 = false)
    (body : ∀ ρ : Locals, ρ.read out = (ρ.bind (.sort .zero)).read b)
    (lhs : NatCode c p Γ x a .carrier) (rhs : NatCode c p Γ y out .carrier) :
    NatCode c p Γ (.call i #[x,y]) (.forallE name a b bi) .carrier := by
  apply NatCode.ofSucc
  intro env ρ lim slots d s valid
  refine Realizes.binaryPrim valid bound entry
    (fun s ok => lhs.demand.sound lim slots d s ok)
    (fun s ok => rhs.demand.sound lim slots d s ok) ?_
  intro v w _ _ hv hw
  have source : Returns c (ρ.read (.forallE name a b bi)) [] (.type none [ρ.read a,ρ.read out]) := by
    refine ⟨1,?_⟩
    rw [body]
    simp only [Locals.read,Spec.read,Spec.eval,Spec.step,dep,Soundness.read_push _ _ ρ.closed]
    rfl
  unfold binaryResult
  split
  · exact .stuck _ _
  split
  · exact .stuck _ _
  exact Carrier.type (xs := [v,w]) source (.cons hv (.cons hw .nil))

theorem index (h : NatCode c p Γ x a .nat) : NatCode c p Γ x a .carrier := by
  refine h.retype ?_
  intro ρ v hv
  change Carrier c v.1 (ρ.read a)
  rcases hv with ⟨n,eq,_,ret⟩ | ⟨r,eq⟩
  · exact eq.symm ▸ Carrier.num ret
  · exact eq.symm ▸ Carrier.stuck r _

end Lean.Kernel.VM.Refinement.Carrier
