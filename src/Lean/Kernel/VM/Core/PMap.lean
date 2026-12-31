/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Uncurry
import all Lean.Kernel.VM.Refinement.MapRule
import all Lean.Kernel.VM.Refinement.MapCode
import all Lean.Kernel.VM.Refinement.Record
import all Lean.Kernel.VM.Refinement.FieldRules
import all Lean.Kernel.VM.Spec

/-! Compile a dependent map when only the element is needed by the callback. -/

namespace Lean.Kernel.VM.Core.PMap
open Lean Refinement

variable {env : Decls} {e : Expr} {Γ : List Slot}

def result (elem : ScalarType) (fn : Slot) :
    Option {ty : ScalarType // ∀ c p, MapRule.Callable c p fn elem ty} := do
  match (dependent := true) fn with
  | .method first out _ =>
    let ⟨⟨actual,.data ty⟩,call⟩ ← invokeTypes (.more first out) 2 | none
    if ok : actual = MapRule.signature elem then
      return ⟨ty,fun c p v t cb => by
        subst actual
        exact ⟨cb.1.1,fun _ _ fields _ ok _ => call cb fields ok⟩⟩
    else none
  | .maker n tag 2 =>
    return ⟨.record n tag (MapRule.signature elem),fun _ _ _ _ h => h _ rfl⟩
  | _ => none

def ctor (ds : DeclBuffer env) (n : Name) (tag count : Nat) :
    Option {d : Decl // ∀ p : Program, Extends (ds.push d) (linked p) →
      RecordLayout (contextAt env p) p ds.size n 1 tag 1 count} := do
  match prim : Spec.primitive? env 134217728 n 1, lookup : env.find? n with
  | none, some (.ctorInfo info) =>
    if ok : info.levelParams.length = 1 ∧ info.numParams = 1 ∧ 1 + info.numFields = count then
      return ⟨⟨n,count,0,0,.ctor tag 1,false⟩,fun p keep => by
        obtain ⟨lt,atIndex⟩ := keep.last
        exact ⟨lt,by rw [atIndex],by rw [atIndex],by rw [atIndex],prim,info,lookup,ok⟩⟩
    else none
  | _,_ => none

def emit (Γ : List Slot) (e : Expr) (ds : DeclBuffer env) :
    Option (Output env Γ e ds) := do
  guard (e.isAppOfArity ``List.brecOn 5)
  match (dependent := true) Γ with
  | [_,.value src,fn,_,_,_] =>
    let ⟨elem,kind⟩ ← (show Option {ty // src = .list ty ∨ src = .chunk ty} from
      match src with
      | .list ty => some ⟨ty,.inl rfl⟩
      | .chunk ty => some ⟨ty,.inr rfl⟩
      | _ => none)
    let ⟨ty,cb⟩ ← result elem fn
    let ⟨g,initial,child⟩ ← MapRule.check (context env) (MapRule.subject e)
    let ⟨nil,h₁⟩ ← ctor ds ``List.nil 0 1
    let ds₁ := ds.push nil
    let ⟨cons,h₂⟩ ← ctor ds₁ ``List.cons 1 3
    let ds₂ := ds₁.push cons
    let body := MapRule.map ds₂.size ds.size ds₁.size .erased .erased
    let decl : Decl := ⟨``List.pmap,7,0,0,.body body,false⟩
    return .scalar (ds₂.push decl) (MapRule.start ds₂.size) (.chunk ty)
      ((Extends.push nil).trans ((Extends.push cons).trans (.push decl))) fun p fields keep => by
        obtain ⟨lt,atIndex⟩ := keep.last
        have h := (Extends.push decl).trans keep
        have link : MapRule.Link (contextAt env p) p ds₂.size ds.size ds₁.size .erased .erased :=
          ⟨.inl rfl,.inl rfl,lt,by rw [atIndex],by rw [atIndex],
            h₁ p ((Extends.push cons).trans h),h₂ p h⟩
        exact MapRule.direct (g := g) (FieldRules.ofFields fields) link kind (cb _ _)
          ⟨initial.nil,initial.cons,initial.fixed,initial.closed⟩
          ⟨child.nil,child.cons,child.fixed,child.closed⟩
  | _ => none

end Lean.Kernel.VM.Core.PMap
