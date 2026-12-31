/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Beta
import all Lean.Kernel.VM.Core.Function
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Carrier
import all Lean.Kernel.VM.Refinement.CarrierCode
import all Lean.Kernel.VM.Refinement.Substitution
import all Lean.Kernel.VM.Spec

/-!
Compile the endpoints of a type cast. The specification compares monomorphic
inductives, their indices and nondependent arrows. Keep precisely these values.
-/

namespace Lean.Kernel.VM.Core.Types
open Lean Refinement

variable {env : Decls} {Γ : List Slot} {ds : DeclBuffer env} {e : Expr}

structure Children (env : Decls) (Γ : List Slot)
    (es : List Expr) (ds : DeclBuffer env) where
  decls : DeclBuffer env
  codes : List Code
  grows : Extends ds decls
  size : codes.length = es.length
  valid : ∀ p : Program, HasFields p → Extends decls (linked p) →
    Carrier.Inputs (contextAt env p) p Γ codes es

def children (next : Lower env) (Γ : List Slot) :
    (es : List Expr) → (ds : DeclBuffer env) → Option (Children env Γ es ds)
  | [], ds => some ⟨ds,[],.refl,rfl,fun _ _ _ => .nil⟩
  | e::es, ds => do
    let x ← next Γ e ds
    let tail ← children next Γ es x.decls
    if ok : x.data? = some .carrier then
      return ⟨tail.decls,x.code::tail.codes,x.grows.trans tail.grows,congrArg Nat.succ tail.size,
        fun p view keep => .cons (x.data ok p view (tail.grows.trans keep)) (tail.valid p view keep)⟩
    else none

def named (next : Lower env) (n : Name) (args : List Expr)
    (info : InductiveVal) (lookup : env.find? n = some (.inductInfo info))
    (form : ∀ ρ : Locals, ρ.read e = apps (.const n 0) (args.map ρ.read)) (ds : DeclBuffer env) :
    Option (Output env Γ e ds) := do
  if ok : info.levelParams.length = 0 ∧
      info.numParams + info.numIndices = args.length then
    match prim : Spec.primitive? env 134217728 n 0 with
    | some _ => none
    | none =>
      let mk := fun vs => Value.type (some n) vs
      let d : Decl := ⟨n,args.length,0,0,.prim (.general args.length 0 mk) .anonymous
        (.type fun _ => ⟨n,rfl,rfl⟩),false⟩
      have valid : ∀ p, Carrier.Source (contextAt env p) n args.length mk :=
        fun _ => ⟨fun _ => rfl,prim,info,lookup,ok⟩
      if empty : args = [] then
        let x : Output env Γ (.const n []) ds :=
          .scalar (ds.push d) (.call ds.size #[]) .carrier (.push d) fun p _ keep => by
            obtain ⟨lt,atIndex⟩ := keep.last
            have src := valid p
            rw [empty] at src
            exact Carrier.constant (f := mk) (mask := 0) ⟨lt,by rw [atIndex]; simp [d,empty]⟩
              (by rw [atIndex]; subst args; exact ⟨_,_,rfl⟩) src
        return x.expand fun ρ => by rw [form,empty]; exact .refl
      else
        let xs ← children next Γ args ds
        return .scalar (xs.decls.push d) (.call xs.decls.size xs.codes.toArray) .carrier
          (xs.grows.trans (.push d)) fun p view keep => by
            obtain ⟨lt,atIndex⟩ := keep.last
            exact Carrier.app (mask := 0) lt (by rw [atIndex])
              (by rw [atIndex]; exact ⟨_,_,rfl⟩) (by simpa using empty)
              (valid p) (by simp [xs.size]) rfl form
              (by rw [List.toList_toArray]; exact xs.valid p view ((Extends.push _).trans keep))
  else none

def index (next : Lower env) : Lower env := fun Γ e ds => do
  let x ← next Γ e ds
  if x.data? == some .carrier then return x
  if ok : x.data? = some .nat then
    return .scalar x.decls x.code .carrier x.grows fun p view keep =>
      Carrier.index (x.data ok p view keep)
  else none

def emit (next : Lower env) : Nat → Lower env
  | 0, _, _, _ => none
  | k+1, Γ, e, ds => do
    let recNext := emit next k
    match (dependent := true) e with
    | .forallE name a b bi =>
      if dep : b.hasLooseBVar 0 = false then
        let body ← Inline.instantiate b (.sort .zero)
        let x ← recNext Γ a ds
        let y ← recNext Γ body.expr x.decls
        if ok : x.data? = some .carrier ∧ y.data? = some .carrier then
          let d : Decl := ⟨.anonymous,2,0,0,.prim (.binary fun u v => .type none #[u,v])
            .anonymous .arrow,false⟩
          return .scalar (y.decls.push d) (.call y.decls.size #[x.code,y.code]) .carrier
            (x.grows.trans (y.grows.trans (.push d))) fun p view keep => by
              obtain ⟨lt,atIndex⟩ := keep.last
              have tail := (Extends.push d).trans keep
              exact Carrier.arrow (out := body.expr) lt (by rw [atIndex]; exact ⟨_,_,rfl⟩) dep body.valid
                (x.data ok.1 p view (y.grows.trans tail)) (y.data ok.2 p view tail)
        else none
      else none
    | .mdata _ a => return (← recNext Γ a ds).expand fun _ _ _ h => h
    | e =>
      let s := site e []
      if s.fn.isLambda && !s.args.isEmpty then
        let app ← beta s.fn s.args
        return (← recNext Γ app.expr ds).expand fun ρ => by
          have source : ρ.read e = apps (ρ.read s.fn) (s.args.map ρ.read) := s.valid ρ
          rw [source]; exact app.valid ρ
      let ⟨.const n [],args,form⟩ := s | index next Γ e ds
      match lookup : env.find? n with
      | some (.inductInfo info) => named recNext n args info lookup form ds
      | _ => index next Γ e ds

-- Erase unused family arguments. A dependent family may use a value
-- in an index of the resulting inductive type.
def family (next : Lower env) : Lower env := fun Γ e ds =>
  match e with
  | .lam _ dom b _ => do
    let arg ← if b.hasLooseBVar 0 then signature? dom else some (.data .erased)
    let x ← family next (arg.slot :: Γ) b ds
    return .lam arg x
  | e => emit next 32 Γ e ds

end Lean.Kernel.VM.Core.Types
