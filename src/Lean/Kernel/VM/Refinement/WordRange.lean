/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.ForallFin
import all Lean.Kernel.VM.Refinement.Word
import all Lean.Kernel.VM.Refinement.WordCons
import all Lean.Kernel.VM.Refinement.WordRules
import all Lean.Kernel.VM.Refinement.RangeRules
import all Lean.Kernel.VM.Refinement.RangeRun
import all Lean.Kernel.VM.Refinement.IntegerEq
import all Lean.Kernel.VM.Refinement.RangeScan
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

/-!
Split the VM's descending traversal into two equal halves. A high bit of
`true` adds `2^n` to each index in the first half. The second half starts
at `2^n-1` and is reachable only if the first half returned true.
-/

namespace Lean.Kernel.VM.Refinement
open Derive Ranges
open Soundness (fill Closed holds run_ok slots slots_closed)

theorem Ranges.ScanOf.shift {P Q : Nat → Bool → Prop} {i j n : Nat} {b : Bool}
    (scan : ScanOf false P i n b) (test : ∀ a, a < n → ∀ v, P (i+a) v → Q (j+a) v) :
    ScanOf false Q j n b := by
  induction scan generalizing j with
  | done => exact .done
  | stop h => exact .stop (test 0 (Nat.zero_lt_succ _) _ h)
  | more h _ ih =>
    refine .more (test 0 (Nat.zero_lt_succ _) _ h) (ih ?_)
    intro a ha v hit
    simp only [Nat.add_assoc,Nat.add_comm 1] at hit ⊢
    exact test (a+1) (Nat.succ_lt_succ ha) v hit

namespace ForallWord

def test (c : Context) (s : Store) (f : Spec.Term) (n i : Nat) (b : Bool) :=
  ∀ x, Closed x → (Word.ty.rep c).holds (.nat (n-1-i),s) x → ForallFin.Decides c (.app f x) b

def entry (first : Bool) (g : Pattern) := if first then root else body g

variable {c : Context} {σ τ : Nat → Spec.Term} {p g : Pattern} {b v first : Bool} {s : Store} {n i : Nat}

theorem Rules.constant (r : Rules c g) (σ τ : Nat → Spec.Term) : fill σ g = fill τ g := by
  rw [← r.fixed, Soundness.fill_replace, Soundness.fill_replace]
  rfl

theorem Rules.same (r : Rules c g) (σ : Nat → Spec.Term) (a b d : Spec.Term) (first : Bool) :
    fill (slots (σ 0) (σ 1) (σ 2) a b d .stuck) (entry first g) = fill σ (entry first g) := by
  cases first
  · simp only [entry, Bool.false_eq_true, ite_false, body, task,fill]
    rw [r.constant _ σ]
    rfl
  · rfl

theorem Rules.rule (r : Rules c g) (first : Bool) : Equations c (entry first g) g := by
  cases first
  · exact r.rest
  · exact r.first

theorem Rules.empty (r : Rules c g) (cl : ∀ i, Closed (σ i)) (ret : Returns c (σ 0) [] (.nat 0))
    (scan : ScanOf false (test c s (σ 2) 1) 0 1 b) :
    ForallFin.Decides c (fill σ (entry first g)) b := by
  have one : test c s (σ 2) 1 0 b := by
    cases scan with
    | stop h => exact h
    | more h tail => cases tail; exact h
  obtain ⟨x,h,cx,ch,obj,bit⟩ := one (fill σ Word.zero) (Soundness.fill_closed cl (by decide))
    (Word.zero_ok r.base cl)
  let τ := slots (σ 0) (σ 1) (σ 2) .stuck x h .stuck
  have ct : ∀ i, Closed (τ i) := slots_closed (cl 0) (cl 1) (cl 2) (fun _ _ => rfl) cx ch (fun _ _ => rfl)
  have ass : holds c.model τ (atZero b) := by
    refine Ranges.append (Ranges.zero_ok (j := 0) ret) ?_
    intro z hz
    simp at hz
    rcases hz with rfl | rfl
    · exact ⟨_,obj.unapp.gives,fun _ => rfl⟩
    · exact ⟨_,bit.gives,fun _ => rfl⟩
  have check := (r.rule first).empty b
  simp only [checkZero, Id.run, pure] at check
  split at check <;> try contradiction
  rename_i a p init
  simp only [Bool.and_eq_true,decide_eq_true_eq] at check
  rw [← r.same σ .stuck x h first]
  exact ⟨_,_,Soundness.fill_closed ct check.1.1,Soundness.fill_closed ct check.1.2,
    probe_ok ct ass init ⟨0,fun _ _ => rfl⟩,probe_ok ct (by simp [holds]) check.2 ⟨0,fun _ _ => rfl⟩⟩

theorem index (b : Bool) (h : i < 2 ^ n) :
    Word.prepend n b (2^n-1-i) = 2^(n+1)-1-((if b then 0 else 2^n)+i) := by
  have lt : 2^n-1-i < 2^n := by omega
  unfold Word.prepend
  rw [Nat.pow_succ]
  cases b
  · simp only [Bool.toNat_false,Nat.shiftLeft_eq,Nat.zero_mul,Nat.zero_or,
      Bool.false_eq_true,ite_false]
    omega
  · rw [Bool.toNat_true,Nat.shiftLeft_eq,Nat.one_mul,Nat.or_comm,Nat.or_two_pow_eq_add_of_lt lt]
    simp only [ite_true]
    omega

theorem push_closed (cl : ∀ i, Closed (σ i)) (b : Bool) (j : Nat) :
    Closed (fill σ (push b j)) :=
  Soundness.fill_closed cl (by simp [push,Word.cons,Word.digit,Pattern.bounded])

theorem Rules.slice (r : Rules c g) (limit : EnoughBytes c) (cl : ∀ i, Closed (σ i))
    (cap : n < Scalar.maxBits) (pred : σ 3 = .lit (.natVal n))
    (scan : ScanOf false (test c s (σ 2) (2^(n+1))) (if b then 0 else 2^n) (2^n) v) :
    ScanOf false (test c s (fill σ (push b 2)) (2^n)) 0 (2^n) v := by
  refine scan.shift ?_
  intro i hi a hit x cx arg
  rw [Nat.zero_add] at arg
  let τ := slots (σ 3) x .stuck .stuck .stuck .stuck .stuck
  have ct : ∀ i, Closed (τ i) := slots_closed (cl 3) cx (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have width : Returns c (τ 0) [] (.nat n) := by change Returns c (σ 3) _ _; rw [pred]; exact ⟨1,rfl⟩
  have rep := Word.cons_ok (r.cons b) ct limit cap width arg
  rw [index b hi] at rep
  obtain ⟨u,h,cu,ch,obj,bit⟩ := hit _ (Soundness.fill_closed ct (by
    simp [Word.inputCons,Word.cons,Word.digit,Pattern.bounded])) rep
  refine ⟨_,_,cu,ch,?_,bit⟩
  apply Reduces.raw
  simp only [Word.cons,Word.digit,fill,Spec.subst,cl _ _ _,BEq.rfl,ite_true]
  exact obj

theorem Rules.quantify (r : Rules c g) (limit : EnoughBytes c) (cl : ∀ i, Closed (σ i))
    (cap : n ≤ Scalar.maxBits) (ret : Returns c (σ 0) [] (.nat n))
    (scan : ScanOf false (test c s (σ 2) (2^n)) 0 (2^n) b) :
    ForallFin.Decides c (fill σ (entry first g)) b := by
  induction n generalizing σ first b with
  | zero => exact r.empty cl ret scan
  | succ n ih =>
    let k := Spec.Term.lit (.natVal n)
    let τ := slots (σ 0) (σ 1) (σ 2) k .stuck .stuck .stuck
    have ct : ∀ i, Closed (τ i) := slots_closed (cl 0) (cl 1) (cl 2)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    have size : Scalar.bounded (n+1) := bounded_of_le (by decide : Scalar.bounded 1048576) cap
    have ass : holds c.model τ (succ 0 3) := Ranges.succ_ok limit size ret rfl
    have sub (high value : Bool)
        (trace : ScanOf false (test c s (τ 2) (2^(n+1))) (if high then 0 else 2^n) (2^n) value) :
        ForallFin.Decides c (fill τ (child g high)) value := by
      let υ := slots k (fill τ (push high 1)) (fill τ (push high 2)) .stuck .stuck .stuck .stuck
      have cu : ∀ i, Closed (υ i) := slots_closed (fun _ _ => rfl)
        (push_closed ct high 1) (push_closed ct high 2)
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      have res := ih (first := false) cu (Nat.le_of_succ_le cap) ⟨1,rfl⟩
        (r.slice (b := high) limit ct cap rfl trace)
      simp only [entry,Bool.false_eq_true,ite_false,body,task,fill] at res
      rw [r.constant υ τ] at res
      exact res
    rw [← r.same σ k .stuck .stuck first]
    apply r.next (r.rule first).next ct ass
    have sizeEq : 2^(n+1) = 2^n+2^n := by rw [Nat.pow_succ,Nat.mul_two]
    have halves : ScanOf false (test c s (τ 2) (2^(n+1))) 0 (2^n+2^n) b := sizeEq ▸ scan
    rcases halves.cut with ⟨hi,rfl⟩ | ⟨hi,lo⟩
    · exact .inl ⟨sub true false hi,rfl⟩
    · rw [Nat.zero_add] at lo
      exact .inr ⟨sub true true hi,sub false b lo⟩

abbrev args := FieldTypes.cons Word.ty .nil

theorem Rules.all {p : Program} {v fn : Value} {d : Nat} (ok : Rules c g)
    (ofNat : Word.checkNat c) (limit : EnoughBytes c) (cl : ∀ i, Closed (σ i))
    (bound : (NatRep c).holds (v,s) (σ 0))
    (arg : (CallbackRep c p args Integer.decision).holds (fn,s) (σ 2))
    (valid : Produced p s.constants s.memo) :
    Realizes (Remember p (Integer.decision.rep c)) s
      (eval p d #[v,.erased,fn] (.all .bitvec (.var 0) (.var 2))) (fill σ root) := by
  refine ForallFin.allDecision (σ := σ) rfl rfl ?_ bound arg valid
  intro n _ width cap
  have limitN : n ≤ Scalar.maxBits := Nat.le_of_not_gt fun h => cap (by
    simp [show (RangeMode.bitvec == .bitvec) = true from rfl,show n > 1048576 from h])
  have size : ForallFin.size .bitvec n = 2^n := by
    simp [ForallFin.size,show (RangeMode.bitvec == .bitvec) = true from rfl,Nat.shiftLeft_eq]
  refine ⟨test c s (σ 2) (2^n),?_,?_⟩
  · intro j hj
    rw [size] at hj
    simp only [ForallFin.position,size,show (RangeMode.bitvec == .bitvec) = true from rfl,ite_true]
    let i := 2^n-1-j
    have lt : i < 2^n := by unfold i; omega
    let τ := slots (σ 0) (.lit (.natVal i)) .stuck .stuck .stuck .stuck .stuck
    have ct : ∀ j, Closed (τ j) := slots_closed (cl 0) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    refine ⟨⟨fill τ Word.input,Soundness.fill_closed ct (by decide),?_⟩,?_⟩
    · intro u
      have small : Scalar.bounded i := (bounded_iff i).mpr (Nat.lt_of_lt_of_le lt
        (Nat.pow_le_pow_right (by decide) limitN))
      have rep := Word.ofNat (s := u) limit ofNat ct width ⟨1,rfl⟩ small
      rw [show Scalar.bits n i = .nat i from by
        simp [Scalar.bits,limitN,Nat.shiftLeft_eq,Nat.mod_eq_of_lt lt]] at rep
      exact rep
    · exact fun _ h x cx rep => h x cx (ScalarType.restate rep)
  · rw [size]
    exact fun _ => ok.quantify (first := true) limit cl limitN width

end ForallWord
end Lean.Kernel.VM.Refinement
