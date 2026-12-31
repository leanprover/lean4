/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.BRec
import all Lean.Kernel.VM.Refinement.Cases
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCtor
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Refinement.Substitution
import all Lean.Kernel.VM.Refinement.Predecessor
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

/-! Expose the two arms of the matcher in a recursion step. -/

namespace Lean.Kernel.VM.Refinement.BRec
open Lean Derive
open Soundness (Closed Gives slots slots_closed fill job run_ok holds)

structure Method (c : Context) (f a b : Expr) : Prop where
  zero : ∀ (ρ : Locals) (h) (cl : Closed h),
    Observes c (.app (.app (ρ.read f) (.const ``Nat.zero 0)) h) ((ρ.push h cl).read a)
  succ : ∀ (ρ : Locals) (h) (cl : Closed h) (k : Nat), EnoughBytes c → Scalar.bounded (k+1) →
    Observes c (.app (.app (ρ.read f) (.app (.const ``Nat.succ 0) (.lit (.natVal k)))) h)
      (((ρ.push h cl).push (.lit (.natVal k)) (by intro _ _; rfl)).read b)

def pat (n : Name) (k : Nat) : Pattern :=
  .app (.app (.app (.app (.app (.const n k) (.hole 0)) (.hole 2)) (.hole 3)) (.hole 4)) (.hole 5)

theorem subst_closed (ρ : Locals) (m x a b h : Expr) (k : Spec.Term := .stuck)
    (cl : Closed k := by intro _ _; rfl) :
    ∀ i, Closed (slots (ρ.read m) .stuck (ρ.read x) (ρ.read a) (ρ.read b) (ρ.read h) .stuck k i) :=
  slots_closed (ρ.read_closed _) (fun _ _ => rfl) (ρ.read_closed _) (ρ.read_closed _)
    (ρ.read_closed _) (ρ.read_closed _) (fun _ _ => rfl) k cl

def selectZero (c : Context) (e : Expr) :
    Option {a : Expr // ∀ ρ : Locals, Observes c (ρ.read e) (ρ.read a)} :=
  match e with
  | .app (.app (.app (.app (.app (.const n us) m) (.const ``Nat.zero [])) a) b) h =>
    if ok : Derive.run c.env c.limit zero (pat n us.length) =
        some (.call 3 [.const ``Unit.unit 0, .hole 5]) then
      some ⟨.app (.app a (.const ``Unit.unit [])) h, fun ρ v hv => by
        refine Returns.of_gives (run_ok (ctx := c.model) (p := pat n us.length) (c := zero)
          (h := .call 3 [.const ``Unit.unit 0, .hole 5]) (subst_closed ρ m (.const ``Nat.zero []) a b h) ?_ ok
          hv.unapp.unapp.gives)
        intro x hx
        obtain rfl := List.mem_singleton.mp hx
        exact ⟨.nat 0, (show Returns c (.const ``Nat.zero 0) [] (.nat 0) from ⟨1, rfl⟩).gives,
          fun _ => rfl⟩⟩
    else none
  | _ => none

def selectSucc (c : Context) (e : Expr) :
    Option {b : Expr // ∀ (ρ : Locals) (k : Nat), ρ.subst 0 = .lit (.natVal k) →
      EnoughBytes c → Scalar.bounded (k+1) → Observes c (ρ.read e) (ρ.read b)} :=
  match e with
  | .app (.app (.app (.app (.app (.const n us) m)
      (.app (.const ``Nat.succ []) (.bvar 0))) a) b) h =>
    if ok : Derive.run c.env c.limit succ (pat n us.length) = some (.call 4 [.hole 7, .hole 5]) then
      some ⟨.app (.app b (.bvar 0)) h, fun ρ k eq limit bound v hv => by
        have ret : Returns c (ρ.read (.bvar 0)) [] (.nat k) := by
          change Returns c (ρ.subst 0) [] (.nat k)
          rw [eq]
          exact ⟨1, rfl⟩
        refine Returns.of_gives (run_ok (ctx := c.model) (p := pat n us.length) (c := succ)
          (h := .call 4 [.hole 7, .hole 5]) (subst_closed ρ m (.app (.const ``Nat.succ []) (.bvar 0)) a b h
          (ρ.subst 0) (ρ.closed 0)) ?_ ok hv.unapp.unapp.gives)
        intro x hx
        obtain rfl := List.mem_singleton.mp hx
        refine ⟨_, (ret.succ limit bound).gives, ?_⟩
        intro ind
        change some (``Nat.succ, [Spec.Term.lit (.natVal k)]) = some (``Nat.succ, [ρ.subst 0])
        rw [eq]⟩
    else none
  | _ => none

structure Branches (c : Context) (f : Expr) where
  base : Expr
  body : Expr
  proof : Method c f base body

def methodBy {c : Context} (f : Expr)
    (openBody : ∀ e : Expr, Option {x : Expr // ∀ ρ : Locals, Reduces c (ρ.read e) (ρ.read x)}) :
    Option (Branches c f) := do
  let f₀ ← Cases.weaken f 1
  let f₁ ← Cases.weaken f 2
  let ⟨src₀, red₀⟩ ← openBody (.app (.app f₀.expr (.const ``Nat.zero [])) (.bvar 0))
  let ⟨src₁, red₁⟩ ← openBody
    (.app (.app f₁.expr (.app (.const ``Nat.succ []) (.bvar 0))) (.bvar 1))
  let ⟨a, ha⟩ ← selectZero c src₀
  let ⟨b, hb⟩ ← selectSucc c src₁
  return ⟨a,b,by
    constructor
    · intro ρ h cl v hv
      let σ := ρ.push h cl
      have ret := red₀ σ (ha σ hv)
      change Returns _ (.app (.app (σ.read f₀.expr) (.const ``Nat.zero 0)) h) [] v at ret
      have eq : σ.read f₀.expr = ρ.read f := f₀.valid σ
      rwa [eq] at ret
    · intro ρ h cl i limit bound v hv
      let σ := (ρ.push h cl).push (.lit (.natVal i)) (by intro _ _; rfl)
      have ret := red₁ σ (hb σ i rfl limit bound hv)
      change Returns _ (.app (.app (σ.read f₁.expr) (.app (.const ``Nat.succ 0) (.lit (.natVal i)))) h)
        [] v at ret
      have eq : σ.read f₁.expr = ρ.read f := f₁.valid σ
      rwa [eq] at ret⟩

-- A mutual recursion step returns a pair. Project the requested result before matching.
def component (side : Option Nat) (t : Spec.Term) : Spec.Term :=
  match side with
  | none => t
  | some i => .proj ``PProd i t

theorem component_observes {c : Context} {t u : Spec.Term} (h : Observes c t u)
    (side : Option Nat) : Observes c (component side t) (component side u) := by
  cases side with
  | none => exact h
  | some i => exact (h.project _ _).observes

structure ListMethod (c : Context) (α f a b : Expr) (side : Option Nat := none) : Prop where
  nil : ∀ (ρ : Locals) (h) (cl : Closed h),
    Observes c (component side (.app (.app (ρ.read f) (.app (.const ``List.nil 1) (ρ.read α))) h))
      ((ρ.push h cl).read a)
  cons : ∀ (ρ : Locals) (h x xs) (cl : Closed h) (cx : Closed x) (ct : Closed xs),
    Observes c (component side (.app (.app (ρ.read f) (.app (.app (.app (.const ``List.cons 1) (ρ.read α)) x) xs)) h))
      ((((ρ.push h cl).push x cx).push xs ct).read b)

structure Matcher (e : Expr) where
  pat : Pattern
  param : Expr
  fill : ∀ ρ : Locals, ∀ σ, σ 2 = ρ.read param → Soundness.fill σ pat = ρ.read e

def matcher : (e : Expr) → Option (Matcher e)
  | .const n us => some ⟨.const n us.length, .sort .zero, fun _ _ _ => rfl⟩
  | .app (.const n us) α =>
    some ⟨.app (.const n us.length) (.hole 2), α, fun _ _ h => congrArg (Spec.Term.app _) h⟩
  | _ => none

def matchList (g xs : Pattern) : Pattern :=
  .app (.app (.app (.app (.app g (.hole 0)) xs) (.hole 3)) (.hole 4)) (.hole 5)

theorem subst (ρ : Locals) (m ty param a b h : Expr) :
    ∀ i, Closed (slots (ρ.read m) (ρ.read ty) (ρ.read param) (ρ.read a) (ρ.read b) (ρ.read h)
      (ρ.subst 1) (ρ.subst 0) i) :=
  slots_closed (ρ.read_closed _) (ρ.read_closed _) (ρ.read_closed _) (ρ.read_closed _)
    (ρ.read_closed _) (ρ.read_closed _) (ρ.closed _) _ (ρ.closed _)

def selectNil (c : Context) (e : Expr) :
    Option {a : Expr // ∀ ρ : Locals, Observes c (ρ.read e) (ρ.read a)} :=
  match e with
  | .app (.app (.app (.app (.app g m)
      (.app (.const ``List.nil [_]) ty)) a) b) h => do
    let op ← matcher g
    if ok : Derive.run c.env c.limit [] (matchList op.pat nilP) =
        some (.call 3 [.const ``Unit.unit 0, .hole 5]) then
      return ⟨.app (.app a (.const ``Unit.unit [])) h, fun ρ v hv => by
        have ret := run_ok (ctx := c.model) (p := matchList op.pat nilP) (c := [])
          (h := .call 3 [.const ``Unit.unit 0, .hole 5]) (subst ρ m ty op.param a b h)
          (by simp [holds]) ok hv.unapp.unapp.gives
        simp only [matchList, Soundness.fill, op.fill ρ (slots (ρ.read m) (ρ.read ty)
          (ρ.read op.param) (ρ.read a) (ρ.read b) (ρ.read h) (ρ.subst 1) (ρ.subst 0)) rfl] at ret
        exact Returns.of_gives ret⟩
    else none
  | _ => none

def selectCons (c : Context) (e : Expr) :
    Option {b : Expr // ∀ ρ : Locals, Observes c (ρ.read e) (ρ.read b)} :=
  match e with
  | .app (.app (.app (.app (.app g m)
      (.app (.app (.app (.const ``List.cons [_]) ty) (.bvar 1)) (.bvar 0))) a) b) h => do
    let op ← matcher g
    if ok : Derive.run c.env c.limit [] (matchList op.pat consP) =
        some (.call 4 [.hole 6, .hole 7, .hole 5]) then
      return ⟨.app (.app (.app b (.bvar 1)) (.bvar 0)) h, fun ρ v hv => by
        have ret := run_ok (ctx := c.model) (p := matchList op.pat consP) (c := [])
          (h := .call 4 [.hole 6, .hole 7, .hole 5]) (subst ρ m ty op.param a b h)
          (by simp [holds]) ok hv.unapp.unapp.unapp.gives
        simp only [matchList, Soundness.fill, op.fill ρ (slots (ρ.read m) (ρ.read ty)
          (ρ.read op.param) (ρ.read a) (ρ.read b) (ρ.read h) (ρ.subst 1) (ρ.subst 0)) rfl] at ret
        exact Returns.of_gives ret⟩
    else none
  | _ => none

structure ListBranches (c : Context) (α f : Expr) (side : Option Nat := none) where
  base : Expr
  body : Expr
  proof : ListMethod c α f base body side

def listMethodBy {c : Context} (α f : Expr) (u : Level) (side : Option Nat)
    (openBody : ∀ e : Expr, Option {x : Expr // ∀ ρ : Locals,
      Reduces c (component side (ρ.read e)) (ρ.read x)}) :
    Option (ListBranches c α f side) := do
  let f₀ ← Cases.weaken f 1
  let f₁ ← Cases.weaken f 3
  let α₀ ← Cases.weaken α 1
  let α₁ ← Cases.weaken α 3
  let ⟨src₀, red₀⟩ ← openBody
    (.app (.app f₀.expr (.app (.const ``List.nil [u]) α₀.expr)) (.bvar 0))
  let ⟨src₁, red₁⟩ ← openBody (.app (.app f₁.expr
    (.app (.app (.app (.const ``List.cons [u]) α₁.expr) (.bvar 1)) (.bvar 0))) (.bvar 2))
  let ⟨a, ha⟩ ← selectNil c src₀
  let ⟨b, hb⟩ ← selectCons c src₁
  return ⟨a,b,by
    constructor
    · intro ρ h cl v hv
      let σ := ρ.push h cl
      have ret := red₀ σ (ha σ hv)
      change Returns _ (component side (.app (.app (σ.read f₀.expr) (.app (.const ``List.nil 1) (σ.read α₀.expr))) h))
        [] v at ret
      have eq : σ.read f₀.expr = ρ.read f := f₀.valid σ
      have et : σ.read α₀.expr = ρ.read α := α₀.valid σ
      rwa [eq, et] at ret
    · intro ρ h x xs cl cx ct v hv
      let σ := ((ρ.push h cl).push x cx).push xs ct
      have ret := red₁ σ (hb σ hv)
      change Returns _ (component side (.app (.app (σ.read f₁.expr)
        (.app (.app (.app (.const ``List.cons 1) (σ.read α₁.expr)) x) xs)) h)) [] v at ret
      have eq : σ.read f₁.expr = ρ.read f := f₁.valid σ
      have et : σ.read α₁.expr = ρ.read α := α₁.valid σ
      rwa [eq, et] at ret⟩

end Lean.Kernel.VM.Refinement.BRec
