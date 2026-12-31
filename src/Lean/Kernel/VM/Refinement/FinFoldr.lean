/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.Decision
import all Lean.Kernel.VM.Refinement.ForallFin
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCtor
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Refinement.DefinitionCheck
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

/-!
Validate the zero and successor equations for the initial and recursive
calls to `Fin.foldr`. The bound and callback stay fixed. The remaining count,
bound proof and accumulator change at every step.
-/

namespace Lean.Kernel.VM.Refinement.FinFoldr
open Derive
open Soundness (Closed slots slots_closed fill run_ok)

def root : Pattern :=
  .app (.app (.app (.app (.const ``Fin.foldr 1) (.hole 0)) (.hole 1)) (.hole 2)) (.hole 3)

def loop (go k h x : Pattern) := Pattern.app (.app (.proj ``PProd 0 (.app go k)) h) x

def child (go : Pattern) := loop go (.hole 4) (.hole 5) (.hole 3)

def zero (i : Nat) : Case :=
  [⟨.call i [],``Nat.zero,[]⟩, ⟨.num 0,``Nat.zero,[]⟩]

def succ (i : Nat) : Case :=
  [⟨.call i [],``Nat.succ,[.hole 7]⟩, ⟨.successor,``Nat.succ,[.hole 7]⟩]

def step (go q h : Pattern) : Head :=
  let index := Pattern.app (.app (.app (.const ``Fin.mk 0) (.hole 1)) (.hole 7)) h
  .jump (loop go (.hole 7) q (.app (.app (.hole 2) index) (.hole 3)))

def keep : Nat → Pattern
  | 0 => .hole 0
  | 1 => .hole 1
  | 2 => .hole 2
  | _ => .stuck

def Equations (c : Context) (go pat : Pattern) (i : Nat) :=
  Derive.run c.env c.limit (zero i) pat = some (.call 3 []) ∧
  ∃ q h, q.bounded 0 ∧ h.bounded 0 ∧ Derive.run c.env c.limit (succ i) pat = some (step go q h)

structure Rules (c : Context) (go : Pattern) : Prop where
  start : Equations c go root 1
  loop : Equations c go (child go) 4
  fresh : go.replace keep = go
  fin : Layout c.env ``Fin.mk ``Fin 0 1 2

def equations (c : Context) (go pat : Pattern) (i : Nat) : Option (PLift (Equations c go pat i)) := do
  let some (.jump (.app (.app _ q) (.app (.app _ (.app _ h)) _))) := Derive.run c.env c.limit (succ i) pat | none
  if ok : Derive.run c.env c.limit (zero i) pat = some (.call 3 []) ∧ q.bounded 0 ∧ h.bounded 0 ∧
      Derive.run c.env c.limit (succ i) pat = some (step go q h) then
    return ⟨ok.1,q,h,ok.2⟩
  else none

def check (c : Context) : Option {go : Pattern // Rules c go} := do
  let some (.jump (.app (.app (.proj _ _ (.app go _)) _) _)) := Derive.run c.env c.limit (succ 1) root | none
  let a ← equations c go root 1
  let b ← equations c go (child go) 4
  let fin ← Definition.checkLayout c.env ``Fin.mk ``Fin 0 1 2
  if ok : go.replace keep = go then return ⟨go,a.down,b.down,ok,fin.down⟩ else none

variable {c : Context} {go : Pattern} {a n f x u h : Spec.Term}

def task (go : Pattern) (start : Bool) (a n f x u h : Spec.Term) : Spec.Term :=
  if start then .app (.app (.app (.app (.const ``Fin.foldr 1) a) n) f) x
  else .app (.app (.proj ``PProd 0 (.app (fill (slots a n f .stuck .stuck) go) u)) h) x

theorem Rules.filled (r : Rules c go) (a n f x u h k : Spec.Term) :
    fill (slots a n f x u h .stuck k) go = fill (slots a n f .stuck .stuck) go := by
  conv => lhs; arg 2; rw [← r.fresh]
  rw [Soundness.fill_replace]
  congr 1
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => rfl

theorem Rules.equations (r : Rules c go) (b : Bool) (a n f x u h k : Spec.Term) (first : b → n = u) :
    let σ := slots a n f x u h .stuck k
    ∃ pat i, Equations c go pat i ∧ task go b a n f x u h = fill σ pat ∧ σ i = u := by
  cases b with
  | true => exact ⟨root,1,r.start,rfl,first rfl⟩
  | false =>
    refine ⟨child go,4,r.loop,?_,rfl⟩
    simp only [task,child,FinFoldr.loop,fill,Bool.false_eq_true,ite_false,r.filled]
    rfl

theorem Rules.base (r : Rules c go) {b : Bool} (first : b → n = u)
    (ca : Closed a) (cn : Closed n) (cf : Closed f) (cx : Closed x) (cu : Closed u) (ch : Closed h)
    (v : Returns c u [] (.nat 0)) : Observes c (task go b a n f x u h) x := by
  obtain ⟨pat,i,rules,eq,src⟩ := r.equations b a n f x u h .stuck first
  rw [eq]
  intro y hy
  rw [← src] at v
  refine Returns.of_gives (run_ok (slots_closed ca cn cf cx cu ch (by intro _ _; rfl)) ?_ rules.1 hy.gives)
  intro w hw
  simp only [zero,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact ⟨_,v.gives,fun _ => rfl⟩
  · exact ⟨.nat 0,⟨0,fun _ _ => rfl⟩,fun _ => rfl⟩

theorem Rules.next (r : Rules c go) {b : Bool} (first : b → n = u)
    (ca : Closed a) (cn : Closed n) (cf : Closed f) (cx : Closed x) (cu : Closed u) (ch : Closed h)
    {k : Nat} (v : Returns c u [] (.nat (k+1))) (limit : EnoughBytes c)
    (small : Scalar.bounded (k+1)) :
    let j := Spec.Term.lit (.natVal k)
    ∃ q g, Closed q ∧ Closed g ∧ Observes c (task go b a n f x u h)
      (task go false a n f (.app (.app f (ForallFin.index n j g)) x) j q) := by
  let j := Spec.Term.lit (.natVal k)
  let σ := slots a n f x u h .stuck j
  have cl : ∀ i, Closed (σ i) := slots_closed ca cn cf cx cu ch (by intro _ _; rfl) j (by intro _ _; rfl)
  obtain ⟨pat,i,rules,eq,src⟩ := r.equations b a n f x u h j first
  obtain ⟨q,g,cq,cg,step⟩ := rules.2
  refine ⟨_,_,Soundness.fill_closed cl cq,Soundness.fill_closed cl cg,?_⟩
  rw [eq]
  intro y hy
  rw [← src] at v
  refine Returns.of_gives (run_ok cl ?_ step ?_)
  · intro w hw
    simp only [succ,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨_,v.gives,fun _ => rfl⟩
    · have lit : Returns c j [] (.nat k) := ⟨1,rfl⟩
      exact ⟨_,(lit.succ limit small).unapp.gives,fun _ => rfl⟩
  · change Soundness.Gives (Soundness.call c.model (.app (.app
      (.proj ``PProd 0 (.app (fill σ go) j)) (fill σ q)) (.app (.app f (ForallFin.index n j (fill σ g))) x)) []) y
    rw [r.filled]
    exact hy.gives

end Lean.Kernel.VM.Refinement.FinFoldr
