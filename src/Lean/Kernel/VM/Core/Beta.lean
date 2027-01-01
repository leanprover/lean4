/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Refinement.Substitution
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.DeriveProofs

/-! Specialize a function before compiling its body. A declaration has no outer locals. -/

namespace Lean.Kernel.VM.Refinement.Batch
open Lean

def bindings (ρ base : Locals) : List Expr → Locals
  | [] => base
  | x :: xs => (bindings ρ base xs).push (ρ.read x) (ρ.read_closed x)

theorem bindingAt (ρ base : Locals) (xs : List Expr) (i : Nat) :
    (bindings ρ base xs).subst i =
      match xs[i]? with
      | some e => ρ.read e
      | none => base.subst (i-xs.length) := by
  induction xs generalizing i with
  | nil => simp [bindings]
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => simpa [bindings, Locals.push, Soundness.push] using ih i

def substitute (outer : Bool) (xs : List Expr) (ys : Array Expr) (table : ys = xs.toArray)
    (d i : Nat) :
    Option (Inline.Replacement (fun ρ => bindings ρ (if outer then ρ else .empty) xs) 0 d i) :=
  match hx : ys[i]? with
  | none =>
    if h : outer then
      let j := i - ys.size
      some ⟨.bvar (d+j),fun ρ => by
        rw [bindingAt,show xs[i]? = none from by simpa [table] using hx]
        simp [Spec.read,show ¬(d+(i-xs.length) < d) by omega,h,j,table]⟩
    else none
  | some x => do
    if eq : d = 0 then return ⟨x, fun ρ => by
      rw [bindingAt,show xs[i]? = some x from by simpa [table] using hx]
      subst d; rfl⟩
    let arg ← Inline.lift x d
    return ⟨arg.expr, fun ρ => by
      rw [bindingAt,show xs[i]? = some x from by simpa [table] using hx]
      have h := arg.valid ρ
      rw [Nat.zero_add] at h
      exact h⟩

def fillArgs (outer : Bool) (body : Expr) (args acc : List Expr) :
    Option {r : Expr // ∀ ρ : Locals,
      Beta (bindings ρ (if outer then ρ else .empty) acc) body (args.map ρ.read) (ρ.read r)} :=
  match args, body with
  | [], body => do
    let r ← Inline.translate (fun ρ => bindings ρ (if outer then ρ else .empty) acc) 0
      (substitute outer acc acc.toArray rfl) body 0
    return ⟨r.expr,fun ρ => by
      have eq : ρ.read r.expr = (bindings ρ (if outer then ρ else .empty) acc).read body := r.valid ρ
      rw [eq]
      exact .nil⟩
  | x::args, .lam _ _ body _ => do
    let r ← fillArgs outer body args (x::acc)
    return ⟨r.val,fun ρ => .cons (ρ.read_closed x) (r.property ρ)⟩
  | _, _ => none

end Lean.Kernel.VM.Refinement.Batch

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
