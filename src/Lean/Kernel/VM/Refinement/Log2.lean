/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCtor
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

/-!
The definition of Nat.log2 uses the input as a bound on the number of divisions.
After each division the remaining iteration count is at least the new dividend.
-/

namespace Lean.Kernel.VM.Refinement.Log2
open Lean Derive
open Soundness (Closed Gives fill run_ok holds)

def root : Pattern := .app (.const ``Nat.log2 0) (.hole 0)
def loop (go : Pattern) : Pattern := .app (.app go (.hole 0)) (.hole 1)
def two : Pattern := .lit (.natVal 2)
def zero : Case := [⟨.call 0 [], ``Nat.zero, []⟩]
def cases (i : Nat) (b : Bool) : Case :=
  [⟨.call 0 [], ``Nat.succ, [.hole 7]⟩, ⟨.op ``Nat.ble [two, .hole i], boolName b, []⟩]
def step (go : Pattern) (i : Nat) : Head :=
  .op ``Nat.succ [.app (.app go (.hole 7)) (.app (.app (.const ``Nat.div 0) (.hole i)) two)]

def rules (c : Context) (pat go : Pattern) (i : Nat) : Bool :=
  decide (Derive.run c.env c.limit zero pat = some (.num 0)) &&
  decide (Derive.run c.env c.limit (cases i false) pat = some (.num 0)) &&
  decide (Derive.run c.env c.limit (cases i true) pat = some (step go i))

def check (c : Context) : Bool := Id.run do
  let some (.op _ [.app (.app go _) _]) := Derive.run c.env c.limit (cases 0 true) root | return false
  return decide (go.replace (fun _ => .stuck) = go) && rules c root go 0 && rules c (loop go) go 1

def inputs (t u : Spec.Term) (k : Nat) : Nat → Spec.Term
  | 0 => t
  | 1 => u
  | _ => .lit (.natVal k)

theorem closed {t u : Spec.Term} (ht : Closed t) (hu : Closed u) (k : Nat) :
    ∀ i, Closed (inputs t u k i) := by
  intro i
  unfold inputs
  split
  · exact ht
  · exact hu
  · intro _ _; rfl

variable {c : Context} {n : Nat} {t : Spec.Term}

theorem loop_sound {go : Pattern} (constant : go.replace (fun _ => .stuck) = go)
    (body : rules c (loop go) go 1) (limit : EnoughBytes c)
    (k : Nat) (σ : Nat → Spec.Term) (pat : Pattern) (i : Nat)
    (ok : rules c pat go i) (cl : ∀ j, Closed (σ j))
    (index : Returns c (σ 0) [] (.nat k)) (pred : σ 7 = .lit (.natVal (k-1)))
    (arg : Returns c (σ i) [] (.nat n)) (small : Scalar.bounded n) (le : n ≤ k) :
    Returns c (fill σ pat) [] (.nat n.log2) := by
  induction k generalizing n σ pat i with
  | zero =>
    have hn : n = 0 := by omega
    subst n
    simp only [rules, Bool.and_eq_true, decide_eq_true_eq] at ok
    apply Returns.of_gives (run_ok cl _ ok.1.1 ⟨0,fun _ _ => rfl⟩)
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact ⟨_,index.gives,fun _ => rfl⟩
  | succ k ih =>
    simp only [rules, Bool.and_eq_true, decide_eq_true_eq] at ok
    have twoRet : Returns c (.lit (.natVal 2)) [] (.nat 2) := ⟨1,rfl⟩
    have test : Returns c (bin ``Nat.ble (.lit (.natVal 2)) (σ i)) [] (boolHead (2 ≤ n)) :=
      .binary (op := fun a b => Spec.bool (a ≤ b)) rfl twoRet arg rfl
    have hyp : holds c.model σ (cases i (2 ≤ n)) := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨_,index.gives,fun _ => by simp [Soundness.shape, Spec.unpack, fill, pred]⟩
      · obtain rfl := List.mem_singleton.mp ha
        exact ⟨_,test.unapp.unapp.gives,fun _ => rfl⟩
    rw [Nat.log2_def]
    split
    · rename_i big
      rw [decide_eq_true big] at hyp
      let u := bin ``Nat.div (σ i) (.lit (.natVal 2))
      let τ := inputs (.lit (.natVal k)) u (k-1)
      have hu : Closed u := by
        intro x d
        simp only [u,bin,Spec.subst,cl i x d]
      have size := bounded_of_le small (Nat.div_le_self n 2)
      have div : Returns c u [] (.nat (n/2)) :=
        .binary (op := fun a b => Spec.numeral c.limit (a/b)) rfl arg twoRet (numeral_ok limit size)
      have child := ih τ (loop go) 1 body (closed (by intro _ _; rfl) hu _) ⟨1,rfl⟩ rfl div size (by omega)
      have same : fill τ go = fill σ go := by
        rw [← constant, Soundness.fill_replace, Soundness.fill_replace]
        rfl
      have bound := bounded_of_le small (by
        have := Nat.log2_le_self (n/2)
        show (n/2).log2 + 1 ≤ n
        omega)
      simp only [loop, fill, same] at child
      apply Returns.of_gives
      refine run_ok cl hyp ok.2 ?_
      simp only [Soundness.job, step, List.map, fill, two, pred, Nat.add_sub_cancel]
      exact (child.succ limit bound).unapp.gives
    · rename_i little
      rw [decide_eq_false little] at hyp
      exact .of_gives (run_ok cl hyp ok.1.2 ⟨0,fun _ _ => rfl⟩)

theorem sound (ok : check c) (limit : EnoughBytes c) (cl : Closed t)
    (arg : Returns c t [] (.nat n)) (small : Scalar.bounded n) :
    Returns c (.app (.const ``Nat.log2 0) t) [] (.nat n.log2) := by
  simp only [check, Id.run, pure] at ok
  split at ok <;> try contradiction
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  exact loop_sound ok.1.1 ok.2 limit n (inputs t t (n-1)) root 0 ok.1.2
    (closed cl cl _) arg rfl arg small (Nat.le_refl n)
end Lean.Kernel.VM.Refinement.Log2
