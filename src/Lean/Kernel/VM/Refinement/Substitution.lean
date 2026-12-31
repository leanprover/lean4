/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Expr
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Closed
import all Lean.Kernel.VM.Closed
import Std.Data.HashMap.Basic
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.DeriveProofs

/-!
The compiler substitutes expressions under binders. A substitution must preserve
the result of `Spec.read`, including the dependency bit on a forall.
-/

namespace Lean.Kernel.VM.Refinement.Inline
open Lean

structure Translation (σ : Locals → Locals) (shift : Nat) (e : Expr) (d : Nat) where
  expr : Expr
  valid : ∀ ρ, Spec.read expr (d + shift) ρ.subst = Spec.read e d (σ ρ).subst

structure Replacement (σ : Locals → Locals) (shift d i : Nat) where
  expr : Expr
  valid : ∀ ρ, Spec.read expr (d + shift) ρ.subst = (σ ρ).subst i

/-- Closed arguments may replace occurrences of an erased slot even under binders. -/
def closedAt : Nat → Expr → Bool
  | d, .bvar i => decide (i < d)
  | d, .app f x => closedAt d f && closedAt d x
  | d, .lam _ _ body _ => closedAt (d+1) body
  | d, .letE _ _ x body _ | d, .forallE _ x body _ => closedAt d x && closedAt (d+1) body
  | d, .mdata _ x | d, .proj _ _ x => closedAt d x
  | _, _ => true

theorem readAt {d : Nat} {e : Expr} (h : closedAt d e)
    (ρ σ : Nat → Spec.Term) (k : Nat) :
    Spec.read e (d+k) ρ = Spec.read e d σ := by
  induction e generalizing d <;>
    simp only [closedAt, Bool.and_eq_true, decide_eq_true_eq] at h <;>
    simp only [Spec.read, show d+k+1 = d+1+k by omega]
  case bvar i => simp [h, show i < d+k by omega]
  case mdata _ _ ih => exact ih h
  all_goals try rfl
  all_goals try congr 1
  all_goals apply_assumption <;> first | exact h | exact h.1 | exact h.2

-- Keep the function spine in tail position when the argument is a closed leaf.
@[inline] def closedLeaf (d : UInt32) (e : @& Expr) : Bool :=
  match e with
  | .bvar i => i < d.toNat
  | .const .. | .lit .. => true
  | _ => false

theorem closedLeaf_sound {d : UInt32} {n : Nat} {e : Expr}
    (h : closedLeaf d e) (hd : d.toNat ≤ n) : closedAt n e := by
  cases e <;> simp [closedLeaf, closedAt] at h ⊢
  omega

-- Zero means the scan did not certify closedness. The machine depth is a lower
-- bound on the actual depth, even when incrementing it wraps around.
def scanAt (d : UInt32) (k : UInt32) (e : @& Expr) : UInt32 :=
  if k ≤ 1 then 0 else
  match e with
  | .bvar i => if i < d.toNat then k-1 else 0
  | .app f x =>
    if closedLeaf d x then scanAt d (k-2) f else
    match f with
    | .const .. => scanAt d (k-2) x
    | _ => scanAt d (scanAt d (k-1) f) x
  | .lam _ _ body _ => scanAt (d+1) (k-1) body
  | .letE _ _ x body _ | .forallE _ x body _ => scanAt (d+1) (scanAt d (k-1) x) body
  | .mdata _ x | .proj _ _ x => scanAt d (k-1) x
  | _ => k-1

theorem scanAt_zero (d : UInt32) (e : Expr) : scanAt d 0 e = 0 := by
  rw [scanAt.eq_def]; rfl

theorem scanAt_closed {d : UInt32} {n : Nat} {k : UInt32} {e : Expr}
    (h : scanAt d k e ≠ 0) (hd : d.toNat ≤ n) : closedAt n e := by
  induction e generalizing d n k <;> rw [scanAt.eq_def] at h <;> split at h <;> try contradiction
  all_goals dsimp only at h
  all_goals simp only [closedAt, Bool.and_eq_true, decide_eq_true_eq]
  case bvar => split at h <;> first | omega | contradiction
  case app f x left right _ =>
    split at h
    · rename_i leaf
      exact ⟨left h hd,closedLeaf_sound leaf hd⟩
    cases f <;> dsimp only at h
    case const => exact ⟨rfl,right h hd⟩
    all_goals exact ⟨left (k := k-1) (fun u => h (by rw [u,scanAt_zero])) hd,right h hd⟩
  all_goals try trivial
  all_goals try solve | rename_i ih _; exact ih h hd
  all_goals
    have next : (d+1).toNat ≤ n+1 := by
      rw [UInt32.toNat_add]
      apply Nat.le_trans (Nat.mod_le ..)
      exact Nat.add_le_add hd (by decide)
  all_goals try solve | rename_i ih _; exact ih h next
  all_goals
    rename_i left right _
    refine ⟨left (k := k-1) ?_ hd,right h next⟩
    intro hx
    rw [hx,scanAt_zero] at h
    contradiction

@[inline] def scan (d : @& Nat) (k : UInt32) (e : @& Expr) : UInt32 :=
  scanAt (UInt32.ofNat d) k e

theorem scan_closed {d : Nat} {k : UInt32} {e : Expr} (h : scan d k e ≠ 0) : closedAt d e := by
  apply scanAt_closed h
  rw [UInt32.toNat_ofNat']
  exact Nat.mod_le ..

-- Recognizers may unfold a shared expression into a tree. Only run
-- them when that tree fits the scan budget.
def smallClosed? (e : Expr) : Option (PLift (closedAt 0 e)) :=
  if h : scan 0 2048 e ≠ 0 then some ⟨scan_closed h⟩ else none

structure Entry (σ : Locals → Locals) (shift : Nat) where
  input : Expr
  depth : Nat
  output : Translation σ shift input depth

-- Distinct subterms can have the same hash at every level of a shared term.
abbrev Cache (σ : Locals → Locals) (shift : Nat) :=
  Std.HashMap (ExprStructEq × Nat) (Entry σ shift)

-- Justify reuse independently of the hash map and Expr.equal.
def reuse {σ : Locals → Locals} {shift : Nat} (cache : Cache σ shift)
    (e : @& Expr) (d : Nat) : Option (Translation σ shift e d) := do
  let entry ← cache[(ExprStructEq.mk e, d)]?
  if hit : entry.depth = d ∧ Lean.Kernel.VM.Closed.same entry.input e then
    return ⟨entry.output.expr, fun ρ => by
      rw [← hit.1, entry.output.valid, Lean.Kernel.VM.Closed.same_agree hit.2]⟩
  else none

inductive Result (α ω : Type) where
  | failed
  | ok (value : α) (cache : ω)

-- Inline the metadata readers here without duplicating Expr.Data’s bit layout.
@[inline] def rangeOf (e : @& Expr) : {v : Nat // v = e.looseBVarRange} := by
  unfold Expr.looseBVarRange Expr.Data.looseBVarRange
  exact ⟨_, rfl⟩

@[inline] def depth (e : @& Expr) : {v : UInt8 // v = e.data.approxDepth} := by
  unfold Expr.Data.approxDepth
  exact ⟨_, rfl⟩

-- Spec.read drops lambda and let domains. Keep them for signature inference and
-- for the dependency bit on an enclosing forall. Skip the traversal when none
-- of the variables in a domain can be substituted.
@[inline] def domain {σ : Locals → Locals} {shift d : Nat} {ω : Type}
    (dom : Expr) (cache : ω) (go : Unit → Result (Translation σ shift dom d) ω) :
    Result Expr ω :=
  if (rangeOf dom).val ≤ d then .ok dom cache else
  match go () with
  | .failed => .failed
  | .ok x c => .ok x.expr c

@[inline] def atVar {σ : Locals → Locals} {shift : Nat}
    (replace : @& (∀ d i, Option (Replacement σ shift d i)))
    (d i : Nat) (x : Expr) (h : x = .bvar i) (cache : ω)
    (done : Translation σ shift x d → α) : Result α ω := Id.run do
  if bound : i < d then
    return .ok (done ⟨x, fun _ => by simp [h, Spec.read, bound, show i < d + shift by omega]⟩) cache
  else
    let some y := replace d (i - d) | return .failed
    return .ok (done ⟨y.expr, fun ρ => by simpa [h, Spec.read, bound] using y.valid ρ⟩) cache

@[inline] def save {σ : Locals → Locals} {shift d : Nat} {e : Expr} (memo : Bool)
    (r : Translation σ shift e d) (cache : Cache σ shift) :
    Result (Translation σ shift e d) (Cache σ shift) :=
  if memo then .ok r (cache.insert (⟨e⟩, d) ⟨e,d,r⟩) else .ok r cache

def visit (σ : Locals → Locals) (shift : Nat)
    (replace : @& (∀ d i, Option (Replacement σ shift d i)))
    (probe : Bool) (e : @& Expr) (d : Nat) (cache : Cache σ shift) :
    Result (Translation σ shift e d) (Cache σ shift) := Id.run do
  -- A binder can share a subterm between its domain, value and body.
  -- Reuse the translation only at the same binder depth.
  let deep := fun t => (depth t).val > 6
  let memo := match e with
    | .app a b | .lam _ a b _ | .forallE _ a b _ => deep a && deep b
    | .letE _ t a b _ => (deep a && deep b) || (deep t && (deep a || deep b))
    | _ => false
  if memo then
    if let some prev := reuse cache e d then return .ok prev cache
  -- Check each candidate subtree once. On budget exhaustion, use the sharing
  -- table for the entire subtree instead of scanning each suffix again.
  let candidate := probe && (rangeOf e).val ≤ d &&
    (e matches .app .. | .lam .. | .forallE .. | .letE ..)
  if candidate then
    if ok : scan d 524288 e ≠ 0 then
      return .ok ⟨e,fun ρ => readAt (scan_closed ok) ρ.subst (σ ρ).subst shift⟩ cache
  let probe := probe && !candidate
  match (dependent := true) e with
  | .bvar i => atVar replace d i (.bvar i) rfl cache id
  | .app f x => do
    -- Constant heads and variable arguments need no intermediate cache result.
    match h : f with
    | .const n us =>
      match hx : x with
      | .bvar i =>
        return atVar replace d i x hx cache fun b => ⟨.app f b.expr,fun ρ => by
          simp only [h,Spec.read,b.valid ρ]⟩
      | _ => pure ()
      let .ok b cache := visit σ shift replace probe x d cache | return .failed
      return .ok ⟨.app (.const n us) b.expr, fun ρ => by simp only [h, Spec.read, b.valid ρ]⟩ cache
    | _ => pure ()
    let .ok a cache := visit σ shift replace probe f d cache | return .failed
    match h : x with
    | .bvar i =>
      return atVar replace d i x h cache fun b => ⟨.app a.expr b.expr, fun ρ => by
        simp only [Spec.read, a.valid ρ, b.valid ρ]⟩
    | _ => pure ()
    let .ok b cache := visit σ shift replace probe x d cache | return .failed
    let r : Translation σ shift (.app f x) d :=
      ⟨.app a.expr b.expr, fun ρ => by simp only [Spec.read, a.valid ρ, b.valid ρ]⟩
    return save memo r cache
  | .lam n dom body bi => do
    let .ok a cache := domain dom cache (fun _ => visit σ shift replace probe dom d cache)
      | return .failed
    let .ok b cache := visit σ shift replace probe body (d+1) cache | return .failed
    return save memo ⟨.lam n a b.expr bi, fun ρ => by
      simp only [Spec.read, show d+shift+1 = d+1+shift by omega, b.valid ρ]⟩ cache
  | .letE n dom a body nd => do
    let .ok ty cache := domain dom cache (fun _ => visit σ shift replace probe dom d cache)
      | return .failed
    let .ok x cache := visit σ shift replace probe a d cache | return .failed
    let .ok b cache := visit σ shift replace probe body (d+1) cache | return .failed
    return save memo ⟨.letE n ty x.expr b.expr nd, fun ρ => by
      simp only [Spec.read, x.valid ρ, show d+shift+1 = d+1+shift by omega, b.valid ρ]⟩ cache
  | .forallE n dom body bi => do
    let .ok x cache := visit σ shift replace probe dom d cache | return .failed
    let .ok b cache := visit σ shift replace probe body (d+1) cache | return .failed
    if dep : b.expr.hasLooseBVar 0 = body.hasLooseBVar 0 then
      return save memo ⟨.forallE n x.expr b.expr bi, fun ρ => by
        simp only [Spec.read, dep, x.valid ρ, show d+shift+1 = d+1+shift by omega, b.valid ρ]⟩ cache
    else return .failed
  | .proj n i x => do
    let .ok a cache := visit σ shift replace probe x d cache | return .failed
    return .ok ⟨.proj n i a.expr, fun ρ => by simp only [Spec.read, a.valid ρ]⟩ cache
  | .mdata _ x => do
    let .ok a cache := visit σ shift replace probe x d cache | return .failed
    return .ok ⟨a.expr, a.valid⟩ cache
  | .sort u => return .ok ⟨.sort u, fun _ => rfl⟩ cache
  | .const n us => return .ok ⟨.const n us, fun _ => rfl⟩ cache
  | .lit l => return .ok ⟨.lit l, fun _ => rfl⟩ cache
  | .mvar _ | .fvar _ => return .failed

def translate (σ : Locals → Locals) (shift : Nat)
    (replace : @& (∀ d i, Option (Replacement σ shift d i)))
    (e : @& Expr) (d : Nat) : Option (Translation σ shift e d) :=
  match visit σ shift replace true e d {} with
  | .ok r _ => some r
  | .failed => none

def lift (x : @& Expr) (k : Nat) : Option (Translation id k x 0) :=
  match x with
  | .bvar i => some ⟨.bvar (k+i), fun ρ => by simp [Spec.read, show ¬(k+i < k) by omega]⟩
  | .const n us => some ⟨.const n us, fun _ => rfl⟩
  | .lit l => some ⟨.lit l, fun _ => rfl⟩
  | .sort u => some ⟨.sort u, fun _ => rfl⟩
  | other => translate id k (fun d i =>
      some ⟨.bvar (d+k+i), fun ρ => by simp [Spec.read, show ¬(d+k+i < d+k) by omega]⟩) other 0

def close (e : Expr) : Option (Translation (fun _ => .empty) 0 e 0) :=
  translate _ 0 (fun _ _ => some ⟨.sort .zero, fun _ => rfl⟩) e 0

def instantiate (body x : Expr) : Option (Translation (fun ρ => ρ.bind x) 0 body 0) :=
  translate (fun ρ => ρ.bind x) 0 (fun d i =>
    match i with
    | 0 => do
      if h : d = 0 then return ⟨x, fun _ => by subst d; rfl⟩
      let arg ← lift x d
      return ⟨arg.expr, fun ρ => by simpa [Locals.bind, Locals.push, Soundness.push, Locals.read] using arg.valid ρ⟩
    | i+1 => some ⟨.bvar (d+i), fun ρ => by
        simp [Spec.read, show ¬(d+i < d) by omega, Locals.bind, Locals.push, Soundness.push]⟩) body 0

theorem share {c : Context} {ρ : Locals} {name : Name} {dom body x : Expr}
    {bi : BinderInfo} :
    Reduces c (ρ.read (.app (.lam name dom body bi) x)) (ρ.read (.letE name dom x body false)) := by
  intro args v h
  obtain ⟨_|fuel, run⟩ := h
  · contradiction
  exact ⟨fuel+2, run⟩

def replaceTop (a : Expr) (ρ : Locals) : Locals :=
  let rest : Locals := ⟨fun i => ρ.subst (i+1), fun i => ρ.closed (i+1)⟩
  rest.push (Locals.empty.read a) (Locals.empty.read_closed a)

def specialize (a body : Expr) (closed : closedAt 0 a) :
    Option {b : Expr // ∀ ρ σ : Locals,
      (σ.push (ρ.read a) (ρ.read_closed a)).read b = (σ.push (ρ.read a) (ρ.read_closed a)).read body} := do
  let r ← translate (replaceTop a) 0 (fun d i =>
    match i with
    | 0 => some ⟨a, fun ρ => by
      change Spec.read a d ρ.subst = Spec.read a 0 Locals.empty.subst
      simpa only [Nat.zero_add] using readAt closed ρ.subst Locals.empty.subst d⟩
    | i+1 => some ⟨.bvar (d+(i+1)), fun ρ => by
        simp [Spec.read, show ¬(d+(i+1) < d) by omega, replaceTop, Locals.push, Soundness.push]⟩) body 0
  return ⟨r.expr, fun ρ σ => by
    have eq : Locals.empty.read a = ρ.read a := readAt closed Locals.empty.subst ρ.subst 0
    let localEnv := σ.push (ρ.read a) (ρ.read_closed a)
    have h : (replaceTop a localEnv).subst = localEnv.subst := by
      funext i
      cases i with
      | zero => exact eq
      | succ i => rfl
    exact (r.valid localEnv).trans (congrArg (Spec.read body 0) h)⟩

end Lean.Kernel.VM.Refinement.Inline
