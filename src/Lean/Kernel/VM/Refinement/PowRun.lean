/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.IntegerArithmetic
import all Lean.Kernel.VM.Refinement.OrderProofs
import all Lean.Kernel.VM.Refinement.PowRules
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs
import all Init.Data.Nat.PowMod

/-! Induct on the recursor fuel. The exponent bounds it from below. -/

namespace Lean.Kernel.VM.Refinement.Power
open Lean Derive
open Soundness (Closed Gives fill holds job run_ok slots slots_closed)
open Integer.Order (cap)

variable {c : Context} {s : Shape} {σ : Nat → Spec.Term} {p q : Pattern} {b e m k : Nat}

structure Small (b e m : Nat) : Prop where
  input : e ≠ 0 → Scalar.bounded b
  exp : Scalar.bounded e
  modulus : Scalar.bounded m
  full : m = 0 → Scalar.bounded (b^e)

theorem Small.result (h : Small b e m) : Scalar.bounded (Nat.powMod b e m) := by
  rw [Nat.powMod_def]
  by_cases z : m = 0
  · simpa only [z,Nat.mod_zero] using h.full z
  exact bounded_of_le h.modulus (Nat.le_of_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero z)))

theorem Small.next (h : Small b e m) : Small (b*b%m) (e/2) m := by
  have full : m = 0 → Scalar.bounded ((b*b%m)^(e/2)) := by
    intro z
    by_cases q : e/2 = 0
    · rw [q,Nat.pow_zero]; rfl
    by_cases p : b = 0
    · rw [p,Nat.zero_mul,Nat.zero_mod,Nat.zero_pow (Nat.pos_of_ne_zero q)]; rfl
    rw [z,Nat.mod_zero,← Nat.pow_two,← Nat.pow_mul]
    exact bounded_of_le (h.full z) (Nat.pow_le_pow_right (Nat.pos_of_ne_zero p) (by omega))
  refine ⟨?_,bounded_of_le h.exp (Nat.div_le_self _ _),h.modulus,full⟩
  intro ne
  by_cases z : m = 0
  · by_cases p : b * b % m = 0
    · rw [p]; rfl
    have le := Nat.pow_le_pow_right (Nat.pos_of_ne_zero p) (show 1 ≤ e/2 by omega)
    rw [Nat.pow_one] at le
    exact bounded_of_le (full z) le
  exact bounded_of_le h.modulus (Nat.le_of_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero z)))

def state (x n d arg : Spec.Term) (k : Nat) :=
  slots x n d arg .stuck .stuck (.lit (.natVal (k+1))) (.lit (.natVal k))

abbrev Fact (c : Context) (σ : Nat → Spec.Term) (a : Assumption) :=
  ∃ v, Gives (job c.model σ a.head) v ∧
    ∀ ind, Soundness.shape ind v = some (a.name,a.fields.map (fill σ))

theorem push {a : Assumption} {as : Case} (h : Fact c σ a)
    (rest : holds c.model σ as) : holds c.model σ (a::as) := by
  intro b mem
  rcases List.mem_cons.mp mem with rfl | m
  · exact h
  · exact rest _ m

theorem eqFact {yes : Bool} (x : Returns c (fill σ p) [] (.nat b))
    (y : Returns c (fill σ q) [] (.nat e)) (h : (b == e) = yes) :
    Fact c σ (test p q yes) := by
  have r : Returns c (bin ``Nat.beq (fill σ p) (fill σ q)) [] (boolHead yes) :=
    .binary (op := fun a k => Spec.bool (a == k)) rfl x y (by rw [h]; rfl)
  exact ⟨_,r.unapp.unapp.gives,fun _ => rfl⟩

theorem closedRun {v : Spec.Value} {h : Head}
    (cl : ∀ i, Closed (σ i)) (rule : Derive.run c.env c.limit [] p = some h)
    (r : Gives (job c.model σ h) v) : Returns c (fill σ p) [] v :=
  .of_gives (run_ok (ctx := c.model) cl (by simp [holds]) rule r)

theorem start (law : Laws c s) (lim : EnoughBytes c) (cl : ∀ i, Closed (σ i))
    (hn : Returns c (σ 1) [] (.nat e)) (small : Scalar.bounded e)
    (pred : σ 7 = .lit (.natVal e)) : holds c.model σ (entry s.fuel s.idx) := by
  have idx := closedRun (c := c) cl law.idx hn.gives
  have inc : Gives (job c.model σ (.inc s.idx)) (.nat (e+1)) := by
    obtain ⟨n,h⟩ := idx.gives
    refine ⟨n,fun j le => ?_⟩
    simp only [job,h j le]
    exact Integer.Order.numeral lim ((bounded_iff _).mp small)
  have f := closedRun cl law.fuel inc
  apply push (eqFact f f (by simp))
  apply push (c := c) (σ := σ) (a := ⟨.inc s.idx,``Nat.succ,[.hole 7]⟩)
    ⟨_,inc,fun _ => by simp [Soundness.shape,Spec.unpack,fill,pred]⟩
  simp [holds]


theorem Laws.filled (law : Laws c s) {τ : Nat → Spec.Term} (same : σ 2 = τ 2) :
    fill σ s.go = fill τ s.go := by
  rw [← law.fixed,Soundness.fill_replace,Soundness.fill_replace]
  congr 1
  funext i
  by_cases h : i = 2
  · subst i; exact same
  · simp [keep,h,fill]

theorem Laws.descend (law : Laws c s) (lim : EnoughBytes c)
    (cl : ∀ i, Closed (σ i)) (pred : σ 7 = .lit (.natVal k))
    (small : Small b e m) (pos : e ≠ 0) (enough : e ≤ k)
    (x : Returns c (σ 0) [] (.nat b)) (n : Returns c (σ 1) [] (.nat e))
    (d : Returns c (σ 2) [] (.nat m)) :
    ∃ τ : Nat → Spec.Term, (∀ i, Closed (τ i)) ∧ holds c.model τ child ∧
      τ 7 = .lit (.natVal (k-1)) ∧ Returns c (τ 0) [] (.nat (b*b%m)) ∧
      Returns c (τ 1) [] (.nat (e/2)) ∧ Returns c (τ 2) [] (.nat m) ∧
      fill σ (pairCall s.go s.pair) = fill τ (body s.go) := by
  have bx : b ≤ cap := Nat.le_of_lt ((bounded_iff _).mp (small.input pos))
  have fit : b*b ≤ cap * cap := Nat.mul_le_mul bx bx
  have mul : Returns c (bin ``Nat.mul (σ 0) (σ 0)) [] (.nat (b*b)) :=
    .binary (op := fun a k => Spec.numeral c.limit (a*k)) rfl x x (Integer.Arithmetic.fits lim fit)
  have mid := closedRun (c := c) cl law.mul mul.unapp.unapp.gives
  have square : Returns c (bin ``Nat.mod (fill σ s.mul) (σ 2)) [] (.nat (b*b%m)) :=
    .binary (op := fun a k => Spec.numeral c.limit (a%k)) rfl mid d
      (Integer.Arithmetic.fits lim (Nat.le_trans (Nat.mod_le ..) fit))
  have two : Returns c (fill σ s.two) [] (.nat 2) := closedRun cl law.two ⟨0,fun _ _ => rfl⟩
  have half : Returns c (bin ``Nat.div (σ 1) (fill σ s.two)) [] (.nat (e/2)) :=
    .binary (op := fun a k => Spec.numeral c.limit (a/k)) rfl n two (numeral_ok lim small.next.exp)
  let τ := state (fill σ s.square) (fill σ s.half) (σ 2) (fill σ s.pair) (k-1)
  have fuel : τ 6 = σ 7 := by
    change Spec.Term.lit (.natVal (k-1+1)) = _
    rw [show k-1+1 = k by omega, pred]
  have pair : Returns c (fill σ s.pair) [] (.ctor ``PSigma.mk [fill σ s.square,fill σ s.half]) :=
    closedRun cl law.pair ⟨0,fun _ _ => rfl⟩
  refine ⟨τ,?_,?_,rfl,closedRun cl law.square square.unapp.unapp.gives,
    closedRun cl law.half half.unapp.unapp.gives,d,?_⟩
  · exact slots_closed (xs := .stuck) (x := .stuck) (t := .lit (.natVal (k-1+1))) (y := .lit (.natVal (k-1)))
      (Soundness.fill_closed cl law.closed.2.1) (Soundness.fill_closed cl law.closed.2.2)
      (cl 2) (Soundness.fill_closed cl law.closed.1) (by intro _ _; rfl) (by intro _ _; rfl)
      (by intro _ _; rfl)
  · intro a mem
    simp only [child,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨.nat (k-1+1), (Returns.gives (c := c) (t := τ 6) (args := []) ⟨1,rfl⟩),fun _ => rfl⟩
    · exact ⟨_,pair.gives,fun _ => rfl⟩
  · simp only [body,pairCall,fill,law.filled (σ := σ) (τ := τ) rfl, fuel]
    rfl


theorem Laws.eval (law : Laws c s) (lim : EnoughBytes c)
    {as : Case} (eq : Equations c s p as) (facts : holds c.model σ as)
    (cl : ∀ i, Closed (σ i)) (pred : σ 7 = .lit (.natVal k))
    (small : Small b e m) (enough : e ≤ k)
    (x : Returns c (σ 0) [] (.nat b)) (n : Returns c (σ 1) [] (.nat e))
    (d : Returns c (σ 2) [] (.nat m)) :
    Returns c (fill σ p) [] (.nat (Nat.powMod b e m)) := by
  induction k using Nat.strongRecOn generalizing b e p as σ with
  | ind k ih =>
    have zero : Returns c (fill σ s.zero) [] (.nat 0) := closedRun cl law.zero ⟨0,fun _ _ => rfl⟩
    have one : Returns c (fill σ s.one) [] (.nat 1) := closedRun cl law.one ⟨0,fun _ _ => rfl⟩
    by_cases hz : e = 0
    · subst e
      rw [Nat.powMod_zero]
      have args := push (eqFact (p := .hole 1) n zero rfl) facts
      have ret : Returns c (bin ``Nat.mod (fill σ s.one) (σ 2)) [] (.nat (1%m)) :=
        .binary (op := fun a k => Spec.numeral c.limit (a%k)) rfl one d
          (numeral_ok lim (bounded_of_le (a := 1) rfl (Nat.mod_le ..)))
      exact .of_gives (run_ok cl args eq.1 ret.unapp.unapp.gives)
    have step := push (eqFact (p := .hole 1) n zero (yes := false) (by simp [hz])) facts
    have two : Returns c (fill σ s.two) [] (.nat 2) := closedRun cl law.two ⟨0,fun _ _ => rfl⟩
    have rem : Returns c (bin ``Nat.mod (σ 1) (fill σ s.two)) [] (.nat (e%2)) :=
      .binary (op := fun a k => Spec.numeral c.limit (a%k)) rfl n two
        (numeral_ok lim (bounded_of_le small.exp (Nat.mod_le ..)))
    have parity := closedRun (c := c) cl law.parity rem.unapp.unapp.gives
    obtain ⟨τ,closed,childFacts,prev,square,half,modulus,eqChild⟩ :=
      law.descend lim cl pred small hz enough x n d
    have recCall := ih (k-1) (by omega) law.childEq childFacts closed prev small.next
      (by omega) square half modulus
    rw [← eqChild] at recCall
    let r := Nat.powMod (b*b%m) (e/2) m
    have unfoldStep : Nat.powMod b e m = if e%2 = 1 then r*b%m else r := by
      rw [Nat.powMod.eq_def]
      simp only [hz,ite_false,r]
    rw [unfoldStep]
    split
    · rename_i odd
      have args := push (eqFact parity one (yes := true) (by simp [odd])) step
      have res : Returns c (fill σ s.resume) [] (.nat r) := closedRun cl law.resume recCall.gives
      have fit : r*b ≤ cap * cap := Nat.mul_le_mul (Nat.le_of_lt ((bounded_iff _).mp small.next.result))
        (Nat.le_of_lt ((bounded_iff _).mp (small.input hz)))
      have mul : Returns c (bin ``Nat.mul (fill σ s.resume) (σ 0)) [] (.nat (r*b)) :=
        .binary (op := fun a k => Spec.numeral c.limit (a*k)) rfl res x (Integer.Arithmetic.fits lim fit)
      have mid := closedRun (c := c) cl law.product mul.unapp.unapp.gives
      have ret : Returns c (bin ``Nat.mod (fill σ s.product) (σ 2)) [] (.nat (r*b%m)) :=
        .binary (op := fun a k => Spec.numeral c.limit (a%k)) rfl mid d
          (Integer.Arithmetic.fits lim (Nat.le_trans (Nat.mod_le ..) fit))
      exact .of_gives (run_ok cl args eq.2.2 ret.unapp.unapp.gives)
    · rename_i even
      have args := push (eqFact parity one (yes := false) (by simp [even])) step
      exact .of_gives (run_ok cl args eq.2.1 recCall.gives)

def call (x n d : Spec.Term) := Spec.Term.app (.app (.app (.const ``Nat.powMod 0) x) n) d

theorem Laws.sound (law : Laws c s) (lim : EnoughBytes c) {t u v : Spec.Term}
    (ct : Closed t) (cu : Closed u) (cv : Closed v) (small : Small b e m)
    (x : Returns c t [] (.nat b)) (n : Returns c u [] (.nat e)) (d : Returns c v [] (.nat m)) :
    Returns c (call t u v) [] (.nat (Nat.powMod b e m)) := by
  let σ := state t u v .stuck e
  have cl : ∀ i, Closed (σ i) := by
    intro i
    unfold σ state slots
    split <;> first | assumption | intro _ _; rfl
  exact law.eval lim law.rootEq (start law lim cl n small.exp rfl) cl rfl small (Nat.le_refl _) x n d

end Lean.Kernel.VM.Refinement.Power
