/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Batch
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Spec

/-! Specialize a function before compiling its body. A declaration has no outer locals. -/

namespace Lean.Kernel.VM.Core
open Lean Refinement

structure Site (e : Expr) (acc : List Expr) where
  fn : Expr
  args : List Expr
  valid : ∀ ρ : Locals, apps (ρ.read e) (acc.map ρ.read) = apps (ρ.read fn) (args.map ρ.read)

def site (e : Expr) (acc : List Expr) : Site e acc :=
  go e acc (fun _ => rfl)
where
  go (x : @& Expr) (ys : List Expr)
      (step : ∀ ρ : Locals, apps (ρ.read e) (acc.map ρ.read) = apps (ρ.read x) (ys.map ρ.read)) :
      Site e acc :=
    match x with
    | .app f a => go f (a :: ys) step
    | x => ⟨x, ys, step⟩

theorem readApps (ρ : Locals) (f : Expr) (args : List Expr) :
    ρ.read (args.foldl Expr.app f) = apps (ρ.read f) (args.map ρ.read) := by
  induction args generalizing f with
  | nil => rfl
  | cons a as ih => exact ih (.app f a)

structure Expansion (source : Locals → Spec.Term) where
  expr : Expr
  valid : ∀ {c : Refinement.Context} (ρ : Locals), Reduces c (source ρ) (ρ.read expr)

structure Block (source : Locals → Spec.Term) where
  head : Expr
  args : List Expr
  valid : ∀ {c : Refinement.Context} (ρ : Locals),
    Reduces c (source ρ) (apps (ρ.read head) (args.map ρ.read))

-- Preserve a specialized history domain until its local slot is known.
def keepHistory (dom : Expr) : Bool := Id.run do
  let .app f x := dom | return false
  unless x.isApp do return false
  let .const (.str ind "below") _ := f.getAppFn | return false
  return ind != ``Nat && ind != ``List && x.getAppArgs.any (·.isApp)

def group (outer : Bool) (fn : Expr) (args : List Expr) :
    Option (Block fun ρ => apps ((if outer then ρ else Locals.empty).read fn) (args.map ρ.read)) :=
  go fn args [] fun _ => .refl
where
  go (body : @& Expr) (ys acc : List Expr)
      (step : ∀ {c : Refinement.Context} (ρ : Locals),
        Reduces c (apps ((if outer then ρ else Locals.empty).read fn) (args.map ρ.read))
          (apps ((Batch.bindings ρ (if outer then ρ else .empty) acc).read body) (ys.map ρ.read))) :
      Option (Block fun ρ => apps ((if outer then ρ else Locals.empty).read fn) (args.map ρ.read)) :=
    match body, ys with
    | .lam nm dom b bi, x :: xs => do
      if xs.isEmpty && x.isBVar && dom.isApp && keepHistory dom && b.hasLooseBVar 0 then
        let ⟨.lam n t body _,proof⟩ ← Batch.fillArgs outer (.lam nm dom b bi) [] acc | none
        return ⟨.letE n t x body false,xs,fun ρ => by
          refine (step ρ).trans (((Reduces.betaMany (proof ρ)).applyMany _).trans ?_)
          refine Reduces.applyMany ?_ (xs.map ρ.read)
          intro args v h
          obtain ⟨_|fuel,run⟩ := h
          · contradiction
          exact Returns.app ⟨fuel+1,run⟩⟩
      go b xs (x :: acc) fun ρ =>
        (step ρ).trans ((Reduces.beta (ρ.read_closed x)).applyMany (xs.map ρ.read))
    | b, xs => do
      let ⟨r,proof⟩ ← Batch.fillArgs outer b [] acc
      return ⟨r,xs,fun ρ => (step ρ).trans ((Reduces.betaMany (proof ρ)).applyMany (xs.map ρ.read))⟩

-- A substituted variable can expose another lambda. Each group consumes at least one argument.
def applyGroups (fuel : Nat) (f : Expr) (args : List Expr) :
    Option (Expansion fun ρ => apps (ρ.read f) (args.map ρ.read)) := do
  if let k+1 := fuel then
    if f.isLambda && !args.isEmpty then
      let g ← group true f args
      let r ← applyGroups k g.head g.args
      return ⟨r.expr,fun ρ => (g.valid ρ).trans (r.valid ρ)⟩
  return ⟨args.foldl Expr.app f,fun ρ => by rw [readApps]; exact .refl⟩

def beta (f : Expr) (args : List Expr) :
    Option (Expansion fun ρ => apps (ρ.read f) (args.map ρ.read)) :=
  applyGroups args.length f args

def instantiate (body : Expr) (args : List Expr) :
    Option (Expansion fun ρ => apps (Spec.term body) (args.map ρ.read)) := do
  let g ← group false body args
  let r ← beta g.head g.args
  return ⟨r.expr,fun ρ => (g.valid ρ).trans (r.valid ρ)⟩

end Lean.Kernel.VM.Core
