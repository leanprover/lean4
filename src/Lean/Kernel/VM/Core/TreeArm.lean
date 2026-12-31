/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Function
import all Lean.Kernel.VM.Refinement.Callback
import all Lean.Kernel.VM.Refinement.Uncurry
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Record
import all Lean.Kernel.VM.Refinement.Constructor
import all Lean.Kernel.VM.Refinement.Link
import all Lean.Kernel.VM.Refinement.Ignored
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Spec

import all Lean.Kernel.VM.Core.Dispatch
import all Lean.Kernel.VM.Core.Jump
import all Lean.Kernel.VM.Core.LoopProofs
import all Lean.Kernel.VM.Core.Layout
import all Lean.Kernel.VM.Core.Eliminator
import all Lean.Kernel.VM.Refinement.Closure

import all Lean.Kernel.VM.Core.TreeJump
import all Lean.Kernel.VM.Core.HistoryProofs
import all Lean.Kernel.VM.Core.AccumulatorRun
import all Lean.Kernel.VM.Refinement.Cases
import all Lean.Kernel.VM.Refinement.TreeRules
import all Lean.Kernel.VM.Refinement.TreeValue
import all Lean.Kernel.VM.Symbolic

import all Lean.Kernel.VM.Core.TreeRun
import all Lean.Kernel.VM.Core.FamilySource
import all Lean.Kernel.VM.Core.Join
import all Lean.Kernel.VM.Core.Beta
import all Lean.Kernel.VM.Core.Signature
import all Lean.Kernel.VM.Core.HistoryMethod
import all Lean.Kernel.VM.Refinement.Substitution
import all Lean.Kernel.VM.Refinement.Definition

/-! Compile a recursive branch with a known constructor and a slot for its history. -/

namespace Lean.Kernel.VM.Core.Tree
open Lean Refinement Derive BRec.Tree

variable {env : Decls} {Γ : List Slot} {ds : DeclBuffer env} {e : Expr}

structure Arm (env : Decls) (Γ : List Slot) (f : Expr)
    (n : Name) (k : Nat) (ts : FieldTypes) (h : Slot) (q : Wide.Plan) (j : Pattern) (ds : DeclBuffer env) where
  decls : DeclBuffer env
  code : Code
  ty : MethodResult
  grows : Extends ds decls
  valid : ∀ p : Program, HasFields p → Extends decls (linked p) →
    Branch env p Γ f n k ts h code ty (q.branch j)

def arm (next : Lower env) (f : Expr) (n : Name) (k : Nat) (ts : FieldTypes)
    (h : Slot) (q : Wide.Plan) {j : Pattern} (minor : Wide.MinorHead q (Cases.count ts) f j 0)
    (ds : DeclBuffer env) : Option (Arm env Γ f n k ts h q j ds) := do
  let size := Cases.count ts
  let src := Expr.app (.app minor.expr (.bvar (size+1))) (.bvar 0)
  let ⟨step,red⟩ ← History.unfoldStep env src
  let x ← next (frame Γ n k ts h) step ds
  return ⟨x.decls,x.code,x.result,x.grows,fun p view keep => by
    intro vs σ limit slots d u valid
    rw [← slotRep]
    apply (x.sound p view keep).sound limit slots d u valid |>.expand
    have r := red σ
    change Reduces _ (.app (.app (Spec.read minor.expr 0 σ.subst) (σ.subst (size+1))) (σ.subst 0)) _ at r
    rw [minor.read] at r
    exact r⟩

def adapt (x y : MethodResult) : Option (PLift (∀ c p v t,
    (x.rep c p).holds v t → (y.rep c p).holds v t)) := do
  if eq : x = y then return ⟨by subst y; exact fun _ _ _ _ h => h⟩
  match (dependent := true) x, y with
  | .data a, .data b =>
    let ⟨out,_,w⟩ ← Widen.common b a
    if ok : out = b then return ⟨by subst out; exact fun c _ => w c⟩
    else none
  | .more a src, .more b dst =>
    if eq : a = b then
      let ⟨w⟩ ← adapt src dst
      return ⟨by
        subst b
        intro c p v t h
        refine ⟨⟨h.1.1,fun vs us fields s ok d live => ?_⟩,h.2⟩
        have r := h.1.2 vs us fields s ok d live
        exact ⟨w c p _ _ r.1,r.2⟩⟩
    else none
  | _, _ => none
termination_by x

end Lean.Kernel.VM.Core.Tree
