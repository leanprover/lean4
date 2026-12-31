/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Pair
import all Lean.Kernel.VM.Core.List
import all Lean.Kernel.VM.Refinement.ListRules
import all Lean.Kernel.VM.Core.Comparator
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.ChunkRead
import all Lean.Kernel.VM.Refinement.IntegerEq
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.Link
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.DeriveProofs

/-! Compile equality, prefix comparison and membership with one comparator per call. -/

namespace Lean.Kernel.VM.Core
open Lean Derive Refinement ListComparison
open Soundness (Closed slots slots_closed fill run_ok)

namespace ListRule

variable {env : Decls}

def decision : Pattern :=
  [.hole 0,.hole 1,.hole 3,.hole 2,.hole 4].foldl Pattern.app
    (.const ``List.instDecidableMemOfLawfulBEq 1)

def has (cmp : Binary) (x xs : Value) := contains cmp x (maxItems+1) xs

def decideHas (cmp : Binary) (x xs : Value) : Value :=
  .ctor ``Decidable.intro 0 #[has cmp x xs,.erased]

theorem decision_ok {c : Refinement.Context} {cmp : Binary} {ty : ScalarType}
    {α i law k xs : Spec.Term} {field proof : Pattern} {v w : Value} {s : Store}
    (entry : Derive.run c.env c.limit [] decision = some (.ctor ``Decidable.intro [field,proof]))
    (closed : field.bounded 0 ∧ proof.bounded 0) (m : Member c field)
    (ca : Closed α) (ci : Closed i) (cl : Closed law) (ck : Closed k) (cs : Closed xs)
    (check : Compares c ty cmp α i)
    (key : (ty.rep c).holds (v,s) k) (input : (ChunkRep (ty.rep c)).holds (w,s) xs) :
    (Integer.decision.rep c).holds (decideHas cmp v w,s) (fill (slots α i k law xs) decision) := by
  have ct : Closed .stuck := fun _ _ => rfl
  have hc := slots_closed ca ci ck cl cs ct ct
  have obj : Returns c (fill (slots α i k law xs) decision) []
      (.ctor ``Decidable.intro [fill (slots α i k law xs) field,fill (slots α i k law xs) proof]) :=
    .of_gives (run_ok (ctx := c.model) hc (by simp [Soundness.holds]) entry ⟨0,fun _ _ => rfl⟩)
  have f := member_ok m ca ci check ck cl cs key input (maxItems+1)
  exact .inl ⟨_,rfl,_,obj,.cons (Soundness.fill_closed hc closed.1)
    (fun s => ScalarType.restate (ty := .bool) f s)
    (.cons (Soundness.fill_closed hc closed.2) (fun _ => .inl rfl) .nil)⟩

def useMember {pat : Pattern} (m : Member (context env) pat) (p : Program) :
    Member (contextAt env p) pat :=
  ⟨m.body,m.fixed,m.stable,m.first,m.step⟩

def compareInput (name : Name) (allowSuffix : Bool) (next : Lower env)
    (Γ : List Slot) (u : Level) (α i xs ys : Expr) (ds : DeclBuffer env) :
    Option (Output env Γ (.app (.app (.app (.app (.const name [u]) α) i) xs) ys) ds) := do
  let x ← next Γ xs ds
  let y ← next Γ ys x.decls
  let ⟨l,hx⟩ ← x.list?
  let ⟨r,hy⟩ ← y.list?
  if h : l = r then
    let ⟨cmp,check⟩ ← comparator env α i l
    if ok : compareCheck allowSuffix (context env) name then
      return .strictPair (B := .chunk l) (R := .bool) name (compareLists allowSuffix cmp (maxItems+1)) x y hx (h.symm ▸ hy)
        fun p ρ limit _ _ _ left right =>
          compare_ok (c := contextAt env p) ok (ρ.read_closed α) (ρ.read_closed i) (check p ρ limit)
            (ρ.read_closed xs) (ρ.read_closed ys) left right _
    else none
  else none

def lower (next : Lower env) : Lower env := fun Γ e ds =>
  match e with
  | .app (.app (.app (.app (.const ``List.beq [u]) α) i) xs) ys =>
    compareInput ``List.beq false next Γ u α i xs ys ds
  | .app (.app (.app (.app (.const ``List.isPrefixOf [u]) α) i) xs) ys =>
    compareInput ``List.isPrefixOf true next Γ u α i xs ys ds
  | .app (.app (.app (.app (.const ``List.elem [_]) α) i) k) xs => do
    let x ← next Γ k ds
    let y ← next Γ xs x.decls
    let ⟨ty,hy⟩ ← y.list?
    if h : x.data? = some ty then
      let ⟨cmp,check⟩ ← comparator env α i ty
      let m ← member (context env) Elem.start
      return .strictPair (R := .bool) ``List.elem (has cmp) x y (x.data h) hy
        fun p ρ limit _ _ _ key input =>
          member_ok (useMember m p) (ρ.read_closed α) (ρ.read_closed i) (check p ρ limit)
            (ρ.read_closed k) (law := .stuck) (fun _ _ => rfl) (ρ.read_closed xs) key input _
    else none
  | .app (.app (.app (.app (.app (.const ``List.instDecidableMemOfLawfulBEq [_]) α) i) law) k) xs => do
    let x ← next Γ k ds
    let y ← next Γ xs x.decls
    let ⟨ty,hy⟩ ← y.list?
    if h : x.data? = some ty then
      let ⟨cmp,check⟩ ← comparator env α i ty
      let c := context env
      match entry : Derive.run c.env c.limit [] decision with
      | some (.ctor ``Decidable.intro [field,proof]) =>
        if ok : field.bounded 0 ∧ proof.bounded 0 then
          let m ← member c field
          return .strictPair (R := Integer.decision) ``List.instDecidableMemOfLawfulBEq (decideHas cmp)
            x y (x.data h) hy fun p ρ limit _ _ _ key input =>
              decision_ok (c := contextAt env p) entry ok (useMember m p)
                (ρ.read_closed α) (ρ.read_closed i) (ρ.read_closed law) (ρ.read_closed k)
                (ρ.read_closed xs) (check p ρ limit) key input
        else none
      | _ => none
    else none
  | _ => none

end ListRule

end Lean.Kernel.VM.Core
