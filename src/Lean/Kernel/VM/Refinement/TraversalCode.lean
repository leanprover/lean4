/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.ListValue
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Constructor
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.General
import all Lean.Kernel.VM.Refinement.StrictCall
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Traversal
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Basic
import all Lean.Kernel.VM.ListOps
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Derive

/-! Check the captured value, the guard for suspended captures and the specialized call. -/

namespace Lean.Kernel.VM.Refinement.TraversalRule
open Lean Derive

variable {c : Context} {p : Program} {s : Store} {Γ : List Slot} {env : Array Value}
  {i j d : Nat} {ty out : ScalarType} {t : Spec.Term}
  {x y slow : Code} {e a b f : Expr} {tree : Formula} {op : Traversal.Operation}

def Link (p : Program) (i : Nat) (k : Nat) (prim : Prim) :=
  i < p.decls.size ∧ p.decls[i]!.arity = k ∧ Implements p.decls[i]!.op prim

variable {elem ret : ScalarType} {src : Expr}

theorem general {inputTy : ScalarType} {fn : Array Value → Value} (link : Link p i 2 (.general 2 3 fn))
    (arg : NatCode c p Γ x a ty) (base : NatCode c p Γ y src inputTy)
    (result : ∀ (ρ : Locals) (s : Store) cap v, EnoughBytes c →
      (ty.rep c).holds (cap,s) (ρ.read a) →
      (inputTy.rep c).holds (v,s) (ρ.read src) →
      (out.rep c).holds (fn #[cap,v],s) (ρ.read e)) :
    NatCode c p Γ (.call i #[x,y]) e out := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  let post := fun (xs : Array Value) (u : Store) =>
    xs.size = 2 ∧ Strict xs ∧ Produced p u.constants u.memo ∧
      (out.rep c).holds (fn xs,u) (ρ.read e)
  refine Realizes.saturatedGeneral (post := post) link.1 link.2.1 (by decide)
    link.2.2 ?_ (fun _ _ h => h.1) ?_
  · refine Arguments.scalar (s := debit s) (arg.ready limit slots) valid Strict.empty ?_
    intro cap u prev strict value
    refine Arguments.scalar (base.ready limit slots) prev strict ?_
    intro v z prev strict input
    exact .nil ⟨rfl,strict,prev,result ρ z cap v limit (ScalarType.restate value _) input⟩
  · rintro vs u ⟨_,strict,prev,ok⟩ _
    exact Realizes.invokeGeneral link.1 link.2.2 strict ok prev

def Correct (c : Context) (tree : Formula) (a : Expr) (ty elem : ScalarType)
    (f : Expr) (ret : ScalarType) :=
  ∀ (ρ : Locals) (s : Store) cap, EnoughBytes c → (ty.rep c).holds (cap,s) (ρ.read a) →
    Callback (elem.rep c) (ret.rep c) s (tree.compile cap) (ρ.read f)

variable {α β : Expr} {u w : Level}

-- An empty input does not impose any condition on the compiled callback.
theorem onNil {fn : Array Value → Value} (link : Link p i 2 (.general 2 3 fn))
    (arg : NatCode c p Γ x a ty) (base : NatCode c p Γ y src (.record ``List.nil 0 .nil))
    (blocked : ∀ cap why, ∃ err, fn #[cap,.stuck why] = .stuck err)
    (nil : ∀ (ρ : Locals) (s : Store) cap, Returns c (ρ.read src) [] (.ctor ``List.nil []) →
      (out.rep c).holds (fn #[cap,.ctor ``List.nil 0 #[]],s) (ρ.read e)) :
    NatCode c p Γ (.call i #[x,y]) e out := by
  apply general link arg base
  intro ρ s cap v _ _ input
  rcases input with ⟨vs,hv,us,ret,fields⟩ | ⟨why,hv⟩
  · have eq : vs = #[] ∧ us = [] := by
      cases fields with
      | nil => simp_all
    obtain ⟨rfl,rfl⟩ := eq
    change v = .ctor ``List.nil 0 #[] at hv
    subst v
    exact nil ρ s cap ret
  · change v = .stuck why at hv
    subst v
    obtain ⟨_,eq⟩ := blocked cap why
    rw [eq]
    exact out.stuck _ _ _ _

theorem mapNilCode (link : Link p i 2 (Traversal.prim .map tree.compile))
    (det : Loop.detect? c.env c.limit ``List.map 2 = some .map)
    (arg : NatCode c p Γ x a ty) (base : NatCode c p Γ y src (.record ``List.nil 0 .nil)) :
    NatCode c p Γ (.call i #[x,y])
      (.app (.app (.app (.app (.const ``List.map [u,w]) α) β) f) src) (.record ``List.nil 0 .nil) := by
  apply onNil link arg base (fun _ _ => ⟨_,rfl⟩)
  intro ρ _ _ ret
  obtain ⟨_,_,_,nil,_⟩ := Soundness.detect_ok (ctx := c.model) det
  have g := readNil (ρ.read_closed src) (ρ.read_closed α) (ρ.read_closed β) (ρ.read_closed f) ret.gives nil
  exact .inl ⟨#[],rfl,[],Returns.of_gives g,.nil⟩

theorem filterNilCode (link : Link p i 2 (Traversal.prim .filter tree.compile))
    (det : Loop.detect? c.env c.limit ``List.filter 1 = some .filter)
    (arg : NatCode c p Γ x a ty) (base : NatCode c p Γ y src (.record ``List.nil 0 .nil)) :
    NatCode c p Γ (.call i #[x,y])
      (.app (.app (.app (.const ``List.filter [u]) α) f) src) (.record ``List.nil 0 .nil) := by
  apply onNil link arg base (fun _ _ => ⟨_,rfl⟩)
  intro ρ _ _ ret
  obtain ⟨_,_,_,nil,_⟩ := Soundness.detect_ok (ctx := c.model) det
  have g := readNil (ρ.read_closed src) (ρ.read_closed α) (ρ.read_closed α) (ρ.read_closed f) ret.gives nil
  exact .inl ⟨#[],rfl,[],Returns.of_gives g,.nil⟩

theorem filterMapNilCode (link : Link p i 2 (Traversal.prim .filterMap tree.compile))
    (det : Loop.detect? c.env c.limit ``List.filterMap 2 = some .filterMap)
    (arg : NatCode c p Γ x a ty) (base : NatCode c p Γ y src (.record ``List.nil 0 .nil)) :
    NatCode c p Γ (.call i #[x,y])
      (.app (.app (.app (.app (.const ``List.filterMap [u,w]) α) β) f) src) (.record ``List.nil 0 .nil) := by
  apply onNil link arg base (fun _ _ => ⟨_,rfl⟩)
  intro ρ _ _ ret
  obtain ⟨_,_,_,nil,_⟩ := Soundness.detect_ok (ctx := c.model) det
  have g := readNil (ρ.read_closed src) (ρ.read_closed α) (ρ.read_closed β) (ρ.read_closed f) ret.gives nil
  exact .inl ⟨#[],rfl,[],Returns.of_gives g,.nil⟩

theorem anyNilCode (link : Link p i 2 (Traversal.prim .any tree.compile))
    (det : Loop.detect? c.env c.limit ``List.any 1 = some .any)
    (arg : NatCode c p Γ x a ty) (base : NatCode c p Γ y src (.record ``List.nil 0 .nil)) :
    NatCode c p Γ (.call i #[x,y])
      (.app (.app (.app (.const ``List.any [u]) α) src) f) .bool := by
  apply onNil link arg base (fun _ _ => ⟨_,rfl⟩)
  intro ρ _ _ ret
  obtain ⟨_,_,_,nil,_⟩ := Soundness.detect_ok (ctx := c.model) det
  have g := readNil (ρ.read_closed src) (ρ.read_closed α) (ρ.read_closed α) (ρ.read_closed f) ret.gives nil
  exact .inl ⟨false,rfl,Returns.of_gives g⟩

theorem mapCode (link : Link p i 2 (Traversal.prim .map tree.compile))
    (det : Loop.detect? c.env c.limit ``List.map 2 = some .map)
    (arg : NatCode c p Γ x a ty) (base : NatCode c p Γ y src (.chunk elem))
    (ok : Correct c tree a ty elem f ret) :
    NatCode c p Γ (.call i #[x,y])
      (.app (.app (.app (.app (.const ``List.map [u,w]) α) β) f) src) (.chunk ret) := by
  apply general link arg base
  intro ρ s cap v limit val input
  exact map (ty := ret) det (ρ.read_closed α) (ρ.read_closed β) (ρ.read_closed f)
    (ρ.read_closed src) (ok ρ _ _ limit val) input 1048576

theorem anyCode (link : Link p i 2 (Traversal.prim .any tree.compile))
    (det : Loop.detect? c.env c.limit ``List.any 1 = some .any)
    (arg : NatCode c p Γ x a ty) (base : NatCode c p Γ y src (.chunk elem))
    (ok : Correct c tree a ty elem f .bool) :
    NatCode c p Γ (.call i #[x,y])
      (.app (.app (.app (.const ``List.any [u]) α) src) f) .bool := by
  apply general link arg base
  intro ρ s cap v limit val input
  exact any (fn := tree.compile) (cap := cap) det (ρ.read_closed α) (ρ.read_closed f)
    (ρ.read_closed src) (ok ρ _ _ limit val) input 1048576

theorem filterCode (link : Link p i 2 (Traversal.prim .filter tree.compile))
    (det : Loop.detect? c.env c.limit ``List.filter 1 = some .filter)
    (arg : NatCode c p Γ x a ty) (base : NatCode c p Γ y src (.chunk elem))
    (ok : Correct c tree a ty elem f .bool) :
    NatCode c p Γ (.call i #[x,y])
      (.app (.app (.app (.const ``List.filter [u]) α) f) src) (.chunk elem) := by
  apply general link arg base
  intro ρ s cap v limit val input
  exact filter (fn := tree.compile) (cap := cap) (ty := elem) det (ρ.read_closed α)
    (ρ.read_closed f) (ρ.read_closed src) (ok ρ _ _ limit val) input 1048576

theorem filterMapCode (link : Link p i 2 (Traversal.prim .filterMap tree.compile))
    (det : Loop.detect? c.env c.limit ``List.filterMap 2 = some .filterMap)
    (arg : NatCode c p Γ x a ty) (base : NatCode c p Γ y src (.chunk elem))
    (ok : Correct c tree a ty elem f (.option ret)) :
    NatCode c p Γ (.call i #[x,y])
      (.app (.app (.app (.app (.const ``List.filterMap [u,w]) α) β) f) src) (.chunk ret) := by
  apply general link arg base
  intro ρ s cap v limit val input
  exact filterMap (fn := tree.compile) (cap := cap) (ty := ret) det (ρ.read_closed α)
    (ρ.read_closed β) (ρ.read_closed f) (ρ.read_closed src) (ok ρ _ _ limit val) input 1048576

end Lean.Kernel.VM.Refinement.TraversalRule
