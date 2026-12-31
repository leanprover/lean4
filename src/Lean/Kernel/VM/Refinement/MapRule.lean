/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

/-!
Validate the equations of a map with a trailing argument, e.g. `List.pmap`.
The argument can change at each recursive call. The VM erases it and the
second operand of the callback. Both arguments remain in the source.
-/

namespace Lean.Kernel.VM.Refinement.MapRule
open Lean Derive
open Soundness (Closed fill fill_closed run_ok)

-- `operator` assigns holes 6, 7 and 8 to the last three binders.
-- We reserve holes 4 and 5 for the head and tail of the list.
-- The symbolic reducer stops at projections of hole 7. Rename the
-- major premise so we can inspect the next recursive step.
def subject (e : Expr) := (operator 0 e).replace (fun i => if i = 7 then .hole 1 else .hole i)

def empty : Case := [⟨.call 1 [], ``List.nil, []⟩]
def full : Case := [⟨.call 1 [], ``List.cons, [.hole 4,.hole 5]⟩]

def recur (g l h : Pattern) := Pattern.app (.proj ``PProd 0 (.app g l)) h
def child (g : Pattern) := recur g (.hole 1) (.hole 6)

def next (g h k : Pattern) :=
  Head.ctor ``List.cons [.app (.app (.hole 8) (.hole 4)) h, recur g (.hole 5) k]

def keep (i : Nat) : Pattern := if i < 8 then .stuck else .hole i

structure Rule (c : Context) (g pat : Pattern) : Prop where
  nil : Derive.run c.env c.limit empty pat = some (.ctor ``List.nil [])
  cons : ∃ h k, h.bounded 0 ∧ k.bounded 0 ∧
    Derive.run c.env c.limit full pat = some (next g h k)
  fixed : g.replace keep = g
  closed : g.bounded 0

def check (c : Context) (pat : Pattern) :
    Option {g : Pattern // Rule c g pat ∧ Rule c g (child g)} := do
  let some (.ctor _ [.app _ h,.app (.proj _ _ (.app g _)) k]) := Derive.run c.env c.limit full pat
    | none
  let ok := fun p => Derive.run c.env c.limit empty p = some (.ctor ``List.nil []) ∧
    Derive.run c.env c.limit full p = some (next g h k)
  if eq : ok pat ∧ ok (child g) ∧ h.bounded 0 ∧ k.bounded 0 ∧ g.replace keep = g ∧ g.bounded 0 then
    return ⟨g,by
      obtain ⟨⟨an,ac⟩,⟨bn,bc⟩,ch,ck,f,b⟩ := eq
      exact ⟨⟨an,⟨h,k,ch,ck,ac⟩,f,b⟩,⟨bn,⟨h,k,ch,ck,bc⟩,f,b⟩⟩⟩
  else none

def inputs (ρ : Locals) (xs pr x t : Spec.Term) : Nat → Spec.Term
  | 4 => x
  | 5 => t
  | 6 => pr
  | 1 => xs
  | i => ρ.subst (i-6)

def task (ρ : Locals) (pat : Pattern) (xs pr : Spec.Term) :=
  fill (inputs ρ xs pr .stuck .stuck) pat

variable {c : Context} {ρ : Locals} {g pat : Pattern} {e : Expr} {xs x t pr : Spec.Term}

theorem inputs_closed (a : Closed xs) (b : Closed pr) (d : Closed x) (f : Closed t) :
    ∀ i, Closed (inputs ρ xs pr x t i) := by
  intro i
  unfold inputs
  split <;> first | assumption | exact ρ.closed _

theorem Rule.stable (r : Rule c g pat) (ρ : Locals) (xs pr x t : Spec.Term) :
    fill (inputs ρ xs pr x t) g = fill (fun i => ρ.subst (i-6)) g := by
  rw [← r.fixed, Soundness.fill_replace, Soundness.fill_replace]
  congr 1
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => rfl

theorem read (ρ : Locals) (e : Expr) (x t : Spec.Term) :
    fill (inputs ρ (ρ.subst 1) (ρ.subst 0) x t) (subject e) = ρ.read e := by
  rw [subject,Soundness.fill_replace]
  unfold Locals.read
  let σ := inputs ρ (ρ.subst 1) (ρ.subst 0) x t
  suffices lemma : ∀ d, fill (fun i => fill σ (if i = 7 then .hole 1 else .hole i))
      (operator d e) = Spec.read e d ρ.subst from lemma 0
  intro d
  induction e generalizing d <;> simp_all only [Spec.read, operator, fill]
  split
  · rfl
  · simp only [fill]
    generalize _ - d = i
    match i with
    | 0 | 1 | _+2 => rfl

theorem Rule.observeNil (r : Rule c g pat) (a : Closed xs) (b : Closed pr)
    (ret : Returns c xs [] (.ctor ``List.nil [])) :
    Returns c (task ρ pat xs pr) [] (.ctor ``List.nil []) := by
  refine Returns.of_gives (run_ok (inputs_closed a b (by intro _ _; rfl) (by intro _ _; rfl)) ?_
    r.nil ⟨0,fun _ _ => rfl⟩)
  intro z hz
  obtain rfl := List.mem_singleton.mp hz
  exact ⟨_,ret.gives,fun _ => rfl⟩

theorem Rule.observeCons (r : Rule c g pat) (a : Closed xs) (b : Closed pr) (d : Closed x)
    (f : Closed t) (ret : Returns c xs [] (.ctor ``List.cons [x,t]))
    (shape : pat = subject e ∧ xs = ρ.subst 1 ∧ pr = ρ.subst 0 ∨ pat = child g) :
    ∃ h k, Closed h ∧ Closed k ∧ Returns c (task ρ pat xs pr) []
      (.ctor ``List.cons [.app (.app (ρ.subst 2) x) h, task ρ (child g) t k]) := by
  let σ := inputs ρ xs pr x t
  have eq : task ρ pat xs pr = fill σ pat := by
    rcases shape with ⟨rfl,rfl,rfl⟩ | rfl
    · have h : ∀ x t, fill (inputs ρ (ρ.subst 1) (ρ.subst 0) x t) (subject e) = ρ.read e :=
        fun x t => read ρ e x t
      exact (h _ _).trans (h x t).symm
    · unfold task child recur σ
      simp only [fill,r.stable]
      rfl
  obtain ⟨h,k,ch,ck,hk⟩ := r.cons
  have cl := inputs_closed (ρ := ρ) a b d f
  refine ⟨fill σ h,fill σ k,fill_closed cl ch,fill_closed cl ck,?_⟩
  rw [eq]
  refine Returns.of_gives (run_ok cl ?_ hk ?_)
  · intro z hz
    obtain rfl := List.mem_singleton.mp hz
    exact ⟨_,ret.gives,fun _ => rfl⟩
  · unfold next task child recur
    simp only [Soundness.job,List.map_cons,List.map_nil, fill,σ,r.stable]
    exact ⟨0,fun _ _ => rfl⟩

end Lean.Kernel.VM.Refinement.MapRule
