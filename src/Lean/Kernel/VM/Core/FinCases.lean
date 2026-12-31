/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Basic
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Function
import all Lean.Kernel.VM.Core.Join
import all Lean.Kernel.VM.Core.Initial
import all Lean.Kernel.VM.Refinement.ForallFin
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.RangeRun
import all Lean.Kernel.VM.Refinement.FinCases
import all Lean.Kernel.VM.Refinement.FinCasesCode
import all Lean.Kernel.VM.Refinement.FieldRules
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Refinement.Callback
import all Lean.Kernel.VM.Refinement.Unavailable

/-! Split on the natural number in a Fin value. Bind the predecessor in the successor arm. -/

namespace Lean.Kernel.VM.Core
open Lean Refinement

def resultArity : (r : MethodResult) →
    Option {n // ∀ c p, FinCases.Branch (r.rep c p) n}
  | .data ty => some ⟨0,fun _ _ => .scalar ty⟩
  | .more args (.data ty) => some ⟨Cases.count args,fun _ _ => .callback args ty⟩
  | _ => none

-- A missing successor arm is unreachable in a singleton vector.
def missingTail {env : Decls} (Γ : List Slot)
    (e : Expr) (out : MethodResult) (ds : DeclBuffer env) :
    {x : Output env Γ e ds // x.result = .more ForallFin.finArgs out} := Id.run do
  let d : Decl := ⟨.anonymous,0,0,0,.unknown,false⟩
  return ⟨⟨ds.push d,.call ds.size #[],.more ForallFin.finArgs out,.push d,by
    intro p _ keep
    obtain ⟨lt,atIndex⟩ := keep.last
    have stuck := Unavailable.unknown (p := p) (i := ds.size) ⟨lt,by rw [atIndex]⟩ (by rw [atIndex])
    refine ⟨rfl,?_⟩
    intro vs ρ _ _ k s valid live
    obtain ⟨⟨why,eq⟩,prev⟩ := stuck (contextAt env p) .bottom vs (ρ.read e) k s valid live
    refine ⟨?_,prev⟩
    generalize eval p k vs (.call ds.size #[]) s = vw at eq ⊢
    obtain ⟨v,w⟩ := vw
    change v = .stuck why at eq
    subst v
    exact Callback.blocked (.more ForallFin.finArgs out) _ p _ _ _⟩,rfl⟩

-- The two arms may return different constructors, including under a callback.
def finArms {env : Decls} (next : Lower env)
    {Γ : List Slot} {z : Expr} {ds : DeclBuffer env} (x : Output env Γ z ds) (f : Expr) :
    (y : Output env Γ z ds) ×
      {fn : Output env Γ f y.decls // fn.result = .more ForallFin.finArgs y.result} := Id.run do
  if let some fn := immediate (Γ := Γ) next f ForallFin.finArgs x.decls then
    if ok : fn.result = .more ForallFin.finArgs x.result then return ⟨x,fn,ok⟩
    match h : fn.result with
    | .data _ => pure ()
    | .more args out =>
      if ha : args = ForallFin.finArgs then
        if let some ⟨ty,l,r⟩ := Widen.combine x.result out then
          let cb := fn.joined (.more ForallFin.finArgs ty) (by rw [h,ha]; exact r.more)
          return ⟨x.joined ty l,cb,rfl⟩
  return ⟨x,missingTail Γ f x.result x.decls⟩

def lowerFinCases {env : Decls} (next : Lower env) : Lower env := fun Γ e ds =>
  match e with
  | .app (.app (.app (.app (.app (.const ``Fin.cases [_]) _) _) z) f) i => do
    let x ← next Γ z ds
    let ⟨x,fn,update⟩ := finArms next x f
    let ⟨arity,branch⟩ ← resultArity x.result
    let j ← next Γ i fn.decls
    let ok ← FinCases.check (context env) arity
    if h : j.data? = some ForallFin.finTy then
      let d : Decl := ⟨``Fin.cases,5,0,0,.body FinCases.body,false⟩
      return ⟨j.decls.push d,.call j.decls.size #[.erased,.erased,x.code,fn.code,j.code],x.result,
        x.grows.trans (fn.grows.trans (j.grows.trans (.push d))),by
          intro p view keep
          have tail := (Extends.push d).trans keep
          obtain ⟨lt,atIndex⟩ := keep.last
          have base := x.sound p view (fn.grows.trans (j.grows.trans tail))
          have step := fn.sound p view (j.grows.trans tail)
          rw [update] at step
          have rep : x.result.slot.rep (contextAt env p) p = x.result.rep (contextAt env p) p := by
            cases x.result <;> rfl
          refine ⟨base.plain,?_⟩
          rw [rep]
          refine FinCases.run (branch (contextAt env p) p) (.ofFields view) ⟨ok.down.zero,ok.down.succ,ok.down.layout⟩ lt
            (by rw [atIndex]) (by rw [atIndex]) ?_ ?_ (j.data h p view tail)
          · rw [← rep]; exact base.sound
          · intro vs ρ limit slots k s valid live
            have v := step.sound limit slots k s valid live
            exact ⟨v.1.1,v.2⟩⟩
    else none
  | _ => none

end Lean.Kernel.VM.Core
