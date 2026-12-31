/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Refinement.Binary
import all Lean.Kernel.VM.Refinement.Link
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Core.Function
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Substitution
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.DeriveProofs

/-! Eta-expand primitive functions so only their saturated calls need lowering rules. -/

namespace Lean.Kernel.VM.Core
open Lean Refinement

def natOp : (n : Name) → Option { ty // NatPrimitive n ty }
  | ``Nat.add => some ⟨_, .add⟩
  | ``Nat.sub => some ⟨_, .sub⟩
  | ``Nat.mul => some ⟨_, .mul⟩
  | ``Nat.div => some ⟨_, .div⟩
  | ``Nat.mod => some ⟨_, .mod⟩
  | ``Nat.gcd => some ⟨_, .gcd⟩
  | ``Nat.land => some ⟨_, .land⟩
  | ``Nat.lor => some ⟨_, .lor⟩
  | ``Nat.xor => some ⟨_, .xor⟩
  | ``Nat.pow => some ⟨_, .pow⟩
  | ``Nat.shiftLeft => some ⟨_, .shiftLeft⟩
  | ``Nat.shiftRight => some ⟨_, .shiftRight⟩
  | ``Nat.beq => some ⟨_, .beq⟩
  | ``Nat.ble => some ⟨_, .ble⟩
  | _ => none

def threshold? (env : Decls) (n : Name) : Option Nat :=
  match env with
  | .kernel _ => none
  | .custom _ maxExponent maxShift =>
    match n with
    | ``Nat.pow => some maxExponent
    | ``Nat.shiftLeft => some maxShift
    | _ => none

-- Fused operations call the primitive directly. Keep the explicit check
-- on the second argument when the elaborator has a threshold for it.
def fusibleNatOp (env : Decls) (n : Name) : Option { ty // NatPrimitive n ty } :=
  if (threshold? env n).isSome then none else natOp n

def exceeds (limit : Nat) : Value → Bool
  | .nat n => n > limit
  | _ => false

def Output.boundedBinary {env : Decls} {Γ : List Slot} {ds : DeclBuffer env} {a b : Expr}
    (n : Name) (f : Binary) (ty : ScalarType) (op : NatPrimitive n ty)
    (impl : scalar? n = some (.binary f)) (limit : Nat)
    (x : Output env Γ a ds) (y : Output env Γ b x.decls)
    (hx : x.data? = some .nat) (hy : y.data? = some .nat) :
    Output env Γ (.app (.app (.const n []) a) b) ds :=
  let checked := fun a b => if exceeds limit b then .stuck `threshold else f a b
  let decl : Decl := ⟨n, 2, 3, 0, .prim (.binary checked), false⟩
  .scalar (y.decls.push decl) (.call y.decls.size #[x.code,y.code]) ty
    (x.grows.trans (y.grows.trans (.push decl))) fun p fields hp => by
      obtain ⟨lt,atIndex⟩ := hp.last
      have keep := (Extends.push decl).trans hp
      refine Fusion.code (f := checked) (input := .nat) (second := .nat) ?_ lt
        ⟨_,_,by rw [atIndex]⟩ (x.data hx p fields (y.grows.trans keep)).demand
        (y.data hy p fields keep).demand
      intro s u v t r lim _ _ hu hv
      unfold checked
      split
      · exact ty.stuck _ _ _ _
      · exact Fusion.applyOp op impl lim hu hv

theorem eta {c : Refinement.Context} {t : Spec.Term} (closed : Soundness.Closed t) :
    Reduces c t (.lam (.app t (.var 0))) := by
  intro args v h
  obtain ⟨_|k,h⟩ := h
  · contradiction
  cases args with
  | nil => contradiction
  | cons a rest =>
    change Spec.eval c.env c.limit k (.app (Spec.subst t a 0) a) rest = some v at h
    rw [closed] at h
    exact Returns.unapp ⟨k,h⟩

variable {env : Decls} {Γ : List Slot}

def etaOne (next : Lower env) {e : Expr} (f : Inline.Translation id 1 e 0)
    (arg : MethodResult) (ds : DeclBuffer env) : Option (Output env Γ e ds) := do
  let body ← next (arg.slot :: Γ) (.app f.expr (.bvar 0)) ds
  let fn : Output env Γ (.lam .anonymous (.sort .zero) _ .default) ds := .lam arg body
  return fn.expand fun ρ => by
    change Reduces _ _ (.lam (.app (Spec.read f.expr (0+1) ρ.subst) (.var 0)))
    rw [f.valid]
    exact eta (ρ.read_closed _)

def primitive (next : Lower env) (n : Name) (ty : ScalarType) (ds : DeclBuffer env) :
    Option (Output env Γ (.const n []) ds) :=
  etaOne next ⟨.const n [],fun _ => rfl⟩ (.data ty) ds

-- Evaluate the captured operand once, in its original scope.
def captureAfter (next : Lower env) {head a : Expr} (f : Inline.Translation id 2 head 0)
    (x : Output env Γ a ds) (ty : ScalarType) :
    Option (Output env Γ (.app head a) ds) := do
  let body ← next (.value ty :: x.result.slot :: Γ)
    (.app (.app f.expr (.bvar 1)) (.bvar 0)) x.decls
  let fn : Output env _ (.lam .anonymous (.sort .zero) _ .default) x.decls := .lam (.data ty) body
  let partialFn : Output env Γ (.letE .anonymous (.sort .zero) _ _ true) ds := .letE x fn
  return partialFn.expand fun ρ => by
    change Reduces _ _ (.letE (ρ.read a)
      (.lam (.app (.app (Spec.read f.expr (0+2) ρ.subst) (.var 1)) (.var 0))))
    rw [f.valid]
    intro args v h
    obtain ⟨_|k,h⟩ := h
    · contradiction
    change Spec.eval _ _ k (Spec.subst
      (.lam (.app (.app (ρ.read head) (.var 1)) (.var 0))) (ρ.read a)) args = some v at h
    simp only [Spec.subst, ρ.read_closed head (ρ.read a) 1] at h
    exact eta (ρ.read_closed _) ⟨k,h⟩

def capture (next : Lower env) (n : Name) (a : Expr) (ty : ScalarType) (ds : DeclBuffer env) :
    Option (Output env Γ (.app (.const n []) a) ds) := do
  captureAfter next ⟨.const n [],fun _ => rfl⟩ (← next Γ a ds) ty

end Lean.Kernel.VM.Core
