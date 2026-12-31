/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Basic
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Range
import all Lean.Kernel.VM.Core.Join
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.RangeRun
import all Lean.Kernel.VM.Refinement.FinFoldr
import all Lean.Kernel.VM.Refinement.FinFoldrRun
import all Lean.Kernel.VM.Refinement.FinFoldl
import all Lean.Kernel.VM.Refinement.FoldCode

/-! Pass the current index to the callback directly, in the order specified by the fold. -/

namespace Lean.Kernel.VM.Core
open Lean Refinement

-- A fold may add items represented more generally than those in its initial value.
def step {env : Decls} {Γ : List Slot} (next : Lower env)
    (rev : Bool) (f : Expr) (ty : ScalarType) (ds : DeclBuffer env) :
    Option ((out : ScalarType) × Predicate env Γ f (FinFoldr.inputs rev ForallFin.finTy out) out ds ×
      PLift (Widen ty out)) := do
  let inputs := FinFoldr.inputs rev ForallFin.finTy
  let ⟨result,fn⟩ ← inferPredicate (Γ := Γ) next f (inputs ty) ds
  if same : result = ty then return ⟨ty, same ▸ fn, ⟨Widen.refl⟩⟩
  let ⟨out,w,_⟩ ← Widen.common ty result
  guard (out != ty)
  let fn ← predicate (Γ := Γ) next f (inputs out) out ds
  return ⟨out, fn, ⟨w⟩⟩

def fold {env : Decls} {Γ : List Slot} (next : Lower env)
    (rev : Bool) (name : Name) (u : Level) (a e f z : Expr) (ds : DeclBuffer env)
    (rule : ∀ (p : Program) (ρ : Locals), EnoughBytes (contextAt env p) → ∀ n, Scalar.bounded n →
      Returns (contextAt env p) (ρ.read e) [] (.nat n) →
      FinFoldr.Steps (contextAt env p) ForallFin.finTy (ρ.read f) rev 0 n (ρ.read z)
        (ρ.read (.app (.app (.app (.app (.const name [u]) a) e) f) z))) :
    Option (Output env Γ (.app (.app (.app (.app (.const name [u]) a) e) f) z) ds) := do
  let ⟨ds,x,.data .nat,g,h⟩ ← next Γ e ds | none
  let ⟨ds,y,.data ty,g',h'⟩ ← next Γ z ds | none
  let ⟨out,fn,⟨w⟩⟩ ← step (Γ := Γ) next rev f ty ds
  let d : Decl := ⟨name,4,0,0,.body (.fold rev (.var 1) (.var 2) (.var 3)),false⟩
  return .scalar (fn.decls.push d) (.call fn.decls.size #[.erased,x,fn.code,y]) out
    (g.trans (g'.trans (fn.grows.trans (.push d)))) fun p view keep => by
      have tail := (Extends.push d).trans keep
      obtain ⟨lt,atIndex⟩ := keep.last
      refine .indexFold (rev := rev) (idx := ForallFin.finTy) ?_ lt (by rw [atIndex])
        (by rw [atIndex]) ⟨(h p view (g'.trans (fn.grows.trans tail))).sound⟩
        (fn.valid p view tail) (w.code ⟨(h' p view (fn.grows.trans tail)).sound⟩)
      exact rule p

def lowerFinFold {env : Decls} (next : Lower env) : Lower env := fun Γ e ds =>
  match e with
  | .app (.app (.app (.app (.const ``Fin.foldr [u]) a) x) f) z => do
    let ⟨go,ok⟩ ← FinFoldr.check (context env)
    fold next true ``Fin.foldr u a x f z ds fun p ρ limit n small value =>
      FinFoldr.sequence (go := go) (h := .stuck) (b := true) ⟨ok.start,ok.loop,ok.fresh,ok.fin⟩ limit (ρ.read_closed a)
        (ρ.read_closed x) (ρ.read_closed f) (ρ.read_closed z) (ρ.read_closed x)
        (by intro _ _; rfl) (fun _ => rfl) small value
  | .app (.app (.app (.app (.const ``Fin.foldl [u]) a) x) f) z => do
    let ⟨⟨go,zero⟩,ok⟩ ← FinFoldl.check (context env)
    fold next false ``Fin.foldl u a x f z ds fun p ρ limit n small value => by
      refine FinFoldl.sequence (go := go) (z := zero) (b := true) ⟨ok.start,ok.loop,ok.fresh,⟨ok.zero.closed,ok.zero.fields⟩,ok.succ⟩ limit (ρ.read_closed a) (ρ.read_closed x)
        (ρ.read_closed f) (ρ.read_closed z) ?_ small value
      intro j _ v cv hv
      exact ⟨v,cv,by rw [Nat.zero_add]; exact hv,fun _ _ _ h => h⟩
  | _ => none

end Lean.Kernel.VM.Core
