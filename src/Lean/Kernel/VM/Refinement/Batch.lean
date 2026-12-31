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

/-! Substitute the arguments of a lambda prefix in one traversal of the body. -/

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
