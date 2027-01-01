/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

/-!
Validate the two equations of `Nat.brecOn`, `List.brecOn` and the recursive result
stored in the first component of its history. The history function is
extracted from the successor equation. Its free variables must be a subset
of the type parameter, motive and step function, which are fixed across calls.
-/

namespace Lean.Kernel.VM.Refinement.BRec
open Lean Derive
open Soundness (Closed Gives slots slots_closed fill fill_closed job run_ok)

def root : Pattern := .app (.app (.app (.const ``Nat.brecOn 1) (.hole 0)) (.hole 2)) (.hole 4)
def child (go : Pattern) : Pattern := .proj ``PProd 0 (.app go (.hole 2))

def zero : Case := [⟨.call 2 [], ``Nat.zero, []⟩]
def succ : Case := [⟨.call 2 [], ``Nat.succ, [.hole 7]⟩]

def base : Head := .call 4 [.const ``Nat.zero 0, .const ``PUnit.unit 1]
def step (go : Pattern) : Head := .call 4 [.app (.const ``Nat.succ 0) (.hole 7), .app go (.hole 7)]

structure Scheme where
  root : Pattern
  empty : Case
  full : Case
  base : Head
  step : Pattern → Head

def natural : Scheme := ⟨root, zero, succ, base, step⟩

def nilP : Pattern := .app (.const ``List.nil 1) (.hole 1)
def consP : Pattern := .app (.app (.app (.const ``List.cons 1) (.hole 1)) (.hole 6)) (.hole 7)

def list : Scheme where
  root := .app (.app (.app (.app (.const ``List.brecOn 2) (.hole 1)) (.hole 0)) (.hole 2)) (.hole 4)
  empty := [⟨.call 2 [], ``List.nil, []⟩]
  full := [⟨.call 2 [], ``List.cons, [.hole 6, .hole 7]⟩]
  base := .call 4 [nilP, .const ``PUnit.unit 1]
  step go := .call 4 [consP, .app go (.hole 7)]

def keep : Nat → Pattern
  | 0 => .hole 0
  | 1 => .hole 1
  | 4 => .hole 4
  | _ => .stuck

structure Rules (c : Context) (go : Pattern) (pat : Pattern) (sch : Scheme := natural) : Prop where
  base : Derive.run c.env c.limit sch.empty pat = some sch.base
  step : Derive.run c.env c.limit sch.full pat = some (sch.step go)
  fresh : go.replace keep = go
  bounded : go.bounded 0

def check (c : Context) (sch : Scheme := natural) :
    Option {go : Pattern // Rules c go sch.root sch ∧ Rules c go (child go) sch} := do
  let some (.call 4 [_,.app go _]) := Derive.run c.env c.limit sch.full sch.root | none
  let ok := fun pat => Derive.run c.env c.limit sch.empty pat = some sch.base ∧
    Derive.run c.env c.limit sch.full pat = some (sch.step go)
  if h : ok sch.root ∧ ok (child go) ∧ go.replace keep = go ∧ go.bounded 0 = true then
    return ⟨go, ⟨h.1.1, h.1.2, h.2.2.1, h.2.2.2⟩, ⟨h.2.1.1, h.2.1.2, h.2.2.1, h.2.2.2⟩⟩
  else none

def input (m f n : Spec.Term) (k a x : Spec.Term := .stuck) :=
  slots m a n .stuck f .stuck x k

def history (go : Pattern) (m f n : Spec.Term) (a : Spec.Term := .stuck) : Spec.Term :=
  .app (fill (input m f .stuck .stuck a) go) n

def task (pat : Pattern) (m f n : Spec.Term) (a : Spec.Term := .stuck) :=
  fill (input m f n .stuck a) pat

variable {c : Context} {go pat : Pattern} {m f n : Spec.Term} {k : Nat} {sch : Scheme}

theorem input_closed (hm : Closed m) (hf : Closed f) (hn : Closed n)
    (k : Spec.Term := .stuck) (hk : Closed k := by intro _ _; rfl)
    (a : Spec.Term := .stuck) (ha : Closed a := by intro _ _; rfl)
    (x : Spec.Term := .stuck) (hx : Closed x := by intro _ _; rfl) :
    ∀ i, Closed (input m f n k a x i) :=
  slots_closed hm ha hn (by intro _ _; rfl) hf (by intro _ _; rfl) hx k hk

theorem Rules.filled (r : Rules c go pat sch) (m f n k : Spec.Term) (a x : Spec.Term := .stuck) :
    fill (input m f n k a x) go = fill (input m f .stuck .stuck a) go := by
  conv => lhs; arg 2; rw [← r.fresh]
  rw [Soundness.fill_replace]
  congr 1
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => rfl

theorem Rules.history_closed (r : Rules c go pat sch) (hm : Closed m) (hf : Closed f)
    (hn : Closed n) (a : Spec.Term := .stuck) (ha : Closed a := by intro _ _; rfl) :
    Closed (history go m f n a) := by
  have cl := fill_closed (input_closed hm hf (n := .stuck) (a := a) (ha := ha) (by intro _ _; rfl)) r.bounded
  intro x d
  simp only [history, Spec.subst, cl x d, hn x d]

theorem Rules.observeZero (r : Rules c go pat) (hm : Closed m) (hf : Closed f)
    (hn : Closed n) (ret : Returns c n [] (.nat 0)) :
    Observes c (task pat m f n)
      (.app (.app f (.const ``Nat.zero 0)) (.const ``PUnit.unit 1)) := by
  intro v hv
  refine Returns.of_gives (run_ok (input_closed hm hf hn) ?_ r.base hv.unapp.unapp.gives)
  intro a ha
  obtain rfl := List.mem_singleton.mp ha
  exact ⟨_, ret.gives, fun _ => rfl⟩

theorem Rules.observeStep (r : Rules c go pat) (hm : Closed m) (hf : Closed f)
    (hn : Closed n) (ret : Returns c n [] (.nat (k+1))) (pattern : pat = root ∨ pat = child go) :
    Observes c (task pat m f n)
      (.app (.app f (.app (.const ``Nat.succ 0) (.lit (.natVal k))))
        (history go m f (.lit (.natVal k)))) := by
  let σ := input m f n (.lit (.natVal k))
  have eq : task pat m f n = fill σ pat := by
    rcases pattern with rfl | rfl
    · rfl
    · change Spec.Term.proj _ _ (.app (fill (input m f n) go) n) =
        .proj _ _ (.app (fill (input m f n (.lit (.natVal k))) go) n)
      rw [r.filled, r.filled m f n]
  intro v hv
  rw [eq]
  refine Returns.of_gives (run_ok (input_closed hm hf hn (.lit (.natVal k))) ?_ r.step ?_)
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact ⟨_, ret.gives, fun _ => rfl⟩
  · change Gives (Soundness.call c.model f [.app (.const ``Nat.succ 0) (.lit (.natVal k)),
      .app (fill (input m f n (.lit (.natVal k))) go) (.lit (.natVal k))]) v
    rw [r.filled]
    exact hv.unapp.unapp.gives

theorem Rules.taskChild (r : Rules c go pat sch) (m f n : Spec.Term) (a : Spec.Term := .stuck) :
    task (child go) m f n a = .proj ``PProd 0 (history go m f n a) := by
  change Spec.Term.proj _ _ (.app (fill (input m f n .stuck a) go) n) = _
  rw [r.filled m f n .stuck a]
  rfl

theorem Rules.observeNil {a : Spec.Term} (r : Rules c go pat list) (hm : Closed m) (hf : Closed f)
    (ha : Closed a) (hn : Closed n) (ret : Returns c n [] (.ctor ``List.nil [])) :
    Observes c (task pat m f n a)
      (.app (.app f (.app (.const ``List.nil 1) a)) (.const ``PUnit.unit 1)) := by
  intro v hv
  refine Returns.of_gives (run_ok (input_closed hm hf hn (a := a) (ha := ha)) ?_ r.base
    hv.unapp.unapp.gives)
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  exact ⟨_, ret.gives, fun _ => rfl⟩

theorem Rules.observeCons {a x xs : Spec.Term} (r : Rules c go pat list) (hm : Closed m)
    (hf : Closed f) (ha : Closed a) (hn : Closed n) (hx : Closed x) (hxs : Closed xs)
    (ret : Returns c n [] (.ctor ``List.cons [x,xs])) (pattern : pat = list.root ∨ pat = child go) :
    Observes c (task pat m f n a)
      (.app (.app f (.app (.app (.app (.const ``List.cons 1) a) x) xs)) (history go m f xs a)) := by
  let σ := input m f n xs a x
  have eq : task pat m f n a = fill σ pat := by
    rcases pattern with rfl | rfl
    · rfl
    · change Spec.Term.proj _ _ (.app (fill (input m f n .stuck a) go) n) =
        .proj _ _ (.app (fill (input m f n xs a x) go) n)
      rw [r.filled m f n .stuck a, r.filled m f n xs a x]
  intro v hv
  rw [eq]
  refine Returns.of_gives (run_ok (input_closed hm hf hn xs hxs a ha x hx) ?_ r.step ?_)
  · intro y hy
    obtain rfl := List.mem_singleton.mp hy
    exact ⟨_, ret.gives, fun _ => rfl⟩
  · change Gives (Soundness.call c.model f [.app (.app (.app (.const ``List.cons 1) a) x) xs,
      .app (fill (input m f n xs a x) go) xs]) v
    rw [r.filled m f n xs a x]
    exact hv.unapp.unapp.gives

structure Method (c : Context) (f a b : Expr) : Prop where
  zero : ∀ (ρ : Locals) (h) (cl : Closed h),
    Observes c (.app (.app (ρ.read f) (.const ``Nat.zero 0)) h) ((ρ.push h cl).read a)
  succ : ∀ (ρ : Locals) (h) (cl : Closed h) (k : Nat), EnoughBytes c → Scalar.bounded (k+1) →
    Observes c (.app (.app (ρ.read f) (.app (.const ``Nat.succ 0) (.lit (.natVal k)))) h)
      (((ρ.push h cl).push (.lit (.natVal k)) (by intro _ _; rfl)).read b)

def component (side : Option Nat) (t : Spec.Term) : Spec.Term :=
  match side with
  | none => t
  | some i => .proj ``PProd i t

structure ListMethod (c : Context) (α f a b : Expr) (side : Option Nat := none) : Prop where
  nil : ∀ (ρ : Locals) (h) (cl : Closed h),
    Observes c (component side (.app (.app (ρ.read f) (.app (.const ``List.nil 1) (ρ.read α))) h))
      ((ρ.push h cl).read a)
  cons : ∀ (ρ : Locals) (h x xs) (cl : Closed h) (cx : Closed x) (ct : Closed xs),
    Observes c (component side (.app (.app (ρ.read f) (.app (.app (.app (.const ``List.cons 1) (ρ.read α)) x) xs)) h))
      ((((ρ.push h cl).push x cx).push xs ct).read b)

end Lean.Kernel.VM.Refinement.BRec
