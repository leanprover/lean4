/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Basic
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

/-!
A strict binding can replace a match that reconstructs its Nat argument in
both arms. Check the source using an arbitrary continuation. The two arms
can pass syntactically different terms. Each must evaluate to the original
number, and the proof uses the actual term when checking the continuation.
-/

namespace Lean.Kernel.VM.Refinement.NatLet
open Lean Derive Soundness

def root (f : Expr) : Pattern := .app (.app (operator 0 f) (.hole 0)) (.hole 1)
def zero : Case := [⟨.call 0 [],``Nat.zero,[]⟩]
def succ : Case := [⟨.call 0 [],``Nat.succ,[.hole 2]⟩]

abbrev increment (h : Option Head) : Prop :=
  h = some (.inc (.hole 2)) ∨ h = some (.op ``Nat.succ [.hole 2])

structure Rules (c : Context) (f : Expr) : Prop where
  z : ∃ t, Derive.run c.env c.limit zero (root f) = some (.call 1 [t]) ∧
    t.bounded 0 ∧ Derive.run c.env c.limit [] t = some (.num 0)
  s : ∃ t, Derive.run c.env c.limit succ (root f) = some (.call 1 [t]) ∧
    t.bounded 0 ∧ increment (Derive.run c.env c.limit [] t)

def rules (c : Context) (f : Expr) : Option (PLift (Rules c f)) := do
  match h₀ : Derive.run c.env c.limit zero (root f), h₁ : Derive.run c.env c.limit succ (root f) with
  | some (.call 1 [z]), some (.call 1 [s]) =>
    if h : z.bounded 0 ∧ Derive.run c.env c.limit [] z = some (.num 0) ∧
        s.bounded 0 ∧ increment (Derive.run c.env c.limit [] s) then
      return ⟨⟨⟨z,h₀,h.1,h.2.1⟩,⟨s,h₁,h.2.2⟩⟩⟩
    else none
  | _, _ => none

def slots (ρ : Locals) (a b : Expr) (k i : Nat) : Spec.Term :=
  if i == 2 then .lit (.natVal k) else holeValues ρ a b i

theorem cl (ρ : Locals) (a b : Expr) (k : Nat) : ∀ i, Closed (slots ρ a b k i) := by
  intro i
  unfold slots
  split
  · exact fun _ _ => rfl
  · exact holeValues_closed _ _ _ _

theorem read (ρ : Locals) (a b : Expr) (k : Nat) (e : Expr) (d : Nat) :
    fill (slots ρ a b k) (operator d e) = Spec.read e d ρ.subst := by
  induction e generalizing d <;> simp_all only [Spec.read, operator, Soundness.fill]
  split
  · rfl
  · simp [Soundness.fill, slots, holeValues]

variable {c : Context} {a b f : Expr} {ρ : Locals} {n : Nat}

theorem Rules.result (r : Rules c f) (limit : EnoughBytes c)
    (small : Scalar.bounded n) (input : Returns c (ρ.read a) [] (.nat n)) (b : Expr) :
    ∃ t, Closed t ∧ Returns c t [] (.nat n) ∧
      Observes c (ρ.read (.app (.app f a) b)) (.app (ρ.read b) t) := by
  have eq (k : Nat) : fill (slots ρ a b k) (root f) = ρ.read (.app (.app f a) b) := by
    simp only [root, fill, read]
    rfl
  cases n with
  | zero =>
    obtain ⟨t,run,bound,value⟩ := r.z
    have hc := cl ρ a b 0
    refine ⟨_,fill_closed hc bound, .of_gives (run_ok hc (by simp [holds]) value ⟨0,fun _ _ => rfl⟩),?_⟩
    intro w hw
    rw [← eq 0]
    refine Returns.of_gives (run_ok (ctx := c.model) hc ?_ run hw.unapp.gives)
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨_,input.gives,fun _ => rfl⟩
  | succ k =>
    obtain ⟨t,run,bound,value⟩ := r.s
    have hc := cl ρ a b k
    refine ⟨_,fill_closed hc bound, ?_,?_⟩
    · rcases value with h | h <;>
        refine .of_gives (run_ok hc (by simp [holds]) h ⟨2,fun m hm => ?_⟩)
      all_goals
        cases m with
        | zero => omega
        | succ m =>
          cases m with
          | zero => omega
          | succ m => exact numeral_ok limit small
    intro w hw
    rw [← eq k]
    refine Returns.of_gives (run_ok (ctx := c.model) hc ?_ run hw.unapp.gives)
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨_,input.gives,fun _ => rfl⟩

end Lean.Kernel.VM.Refinement.NatLet

namespace Lean.Kernel.VM.Refinement
open Lean

theorem NatCode.natLet {c p Γ x y f a b α name d bi} (rules : NatLet.Rules c f)
    (value : NatCode c p Γ x a .nat)
    (body : NatCode c p (.value .nat :: Γ) y b α) :
    NatCode c p Γ (.natLet x y) (.app (.app f a) (.lam name d b bi)) α := by
  apply NatCode.ofSucc
  intro env ρ limit slots depth s valid
  rw [eval.eq_def]
  apply Realizes.tick
  refine Realizes.bind (value.demand.sound limit slots depth _ valid) ?_ ?_
  · intro v
    repeat' first | exact NoRefuel.pure _ | exact NoRefuel.eval _ _ _ _ | dsimp only | split
  intro v u h live
  obtain ⟨h, prev⟩ := h
  rcases h with ⟨n,eq,small,input⟩ | ⟨r,eq⟩
  · change v = .nat n at eq
    subst v
    obtain ⟨t,cl,rep,obs⟩ := rules.result limit small input (.lam name d b bi)
    have next := slots.pushTerm (ty := .nat) (v := .nat n) (s := u) cl (.inl ⟨n,rfl,small,rep⟩)
    obtain ⟨result,after⟩ := body.sound limit next depth u prev live
    exact ⟨ScalarType.observes (ScalarType.observes result (Reduces.beta cl).observes) obs,after⟩
  · change v = .stuck r at eq
    subst v
    exact ⟨α.stuck _ _ _ _,prev⟩

end Lean.Kernel.VM.Refinement
