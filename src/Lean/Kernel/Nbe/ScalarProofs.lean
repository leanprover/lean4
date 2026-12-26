/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import Init.ByCases
import Init.Data.List.Find
import Init.Data.Option.Lemmas
import all Lean.Kernel.Nbe.Spec
import all Lean.Kernel.Nbe.Basic
import all Lean.Kernel.Nbe.Number
import all Lean.Kernel.Nbe.Derive
import all Lean.Kernel.Nbe.DeriveProofs
import all Lean.Kernel.Nbe.Numeric

/-!
Correctness of the arithmetic and byte operations used by specialized loops
and by the packed data check for `Eq.rec`.
-/

namespace Lean.Kernel.Nbe.Soundness.NumericProof
open Machine Derive Machine.Numeric

variable {ctx : Context} {σ : Nat → Spec.Term} {p : Pattern} {x : Number}
  {acc n : Nat} {t s : Spec.Term}

def Computes (ctx : Context) (t : Spec.Term) (n : Nat) := Gives (call ctx t []) (.nat n)

theorem const_num {d : Nat} {p : Pattern}
    (hs : ∀ i, Closed (σ i)) (he : run ctx.env ctx.maxBytes [] p = some (.num d)) :
    Computes ctx (fill σ p) d :=
  run_ok hs (by simp [holds]) he ⟨0,fun _ _ => rfl⟩

theorem state {p : Pattern} (hs : ∀ i, Closed (σ i))
    (hx : Computes ctx (σ 4) x.val)
    (he : run ctx.env ctx.maxBytes [] p = some (.call 4 [])) :
    Computes ctx (fill σ p) x.val :=
  run_ok hs (by simp [holds]) he hx

theorem inc_ok {i : Nat} (h : Computes ctx t i) (hs : numBytes (i+1) ≤ ctx.maxBytes) :
    Gives (call ctx (.const ``Nat.succ 0) [t]) (.nat (i+1)) := by
  obtain ⟨k,hk⟩ := h
  apply Gives.step
  refine ⟨k, fun n hn => ?_⟩
  have he := hk n hn
  change Spec.eval _ _ _ _ _ = _ at he
  simp [Spec.step, Spec.constant, Spec.primitive?, he, bind, Option.bind, Spec.numeral,
    show Spec.numBytes = numBytes from rfl, hs]

theorem add_one_ok {i : Nat} {q : Pattern} (h : Computes ctx (fill σ q) i)
    (hs : numBytes (i+1) ≤ ctx.maxBytes) : Gives (job ctx σ (.inc q)) (.nat (i+1)) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k, fun n hn => ?_⟩
  simp only [job, hk n hn, bind, Option.bind, Spec.numeral, show Spec.numBytes = numBytes from rfl,
    hs, ↓reduceIte]

theorem op_ok (op : Op) {y : Spec.Term} {d : Nat}
    (hx : Computes ctx t x.val) (hy : Computes ctx y d)
    (hs : numBytes (op.apply x d).val ≤ ctx.maxBytes) :
    Gives (call ctx (.const op.name 0) [t,y]) (.nat (op.apply x d).val) := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  apply Gives.step
  refine ⟨max i j, fun k hk => ?_⟩
  simp only [call] at hi hj
  cases op <;> simp only [Op.apply, Op.name, Number.val_div, Number.val_sub, Number.val_mul,
    Number.val_shiftRight, show ∀ n, (Number.lit n).val = n from fun _ => rfl, Spec.step, Spec.constant, Spec.primitive?, Spec.binary,
    hi k (by omega), hj k (by omega), bind, Option.bind, Spec.numeral,
    show Spec.numBytes = numBytes from rfl] at hs ⊢ <;> simp [hs]

theorem twoPowEight (h : 64 ≤ ctx.maxBytes)
    (ht : Computes ctx t 2) (hs : Computes ctx s 8) :
    Gives (call ctx (.const ``Nat.pow 0) [t,s]) (.nat 256) := by
  obtain ⟨i,hi⟩ := ht
  obtain ⟨j,hj⟩ := hs
  apply Gives.step
  refine ⟨max i j, fun k hk => ?_⟩
  simp only [call] at hi hj
  simp only [Spec.step, Spec.constant, Spec.primitive?, Spec.binary, hi k (by omega), hj k (by omega), bind, Option.bind]
  simp [Spec.numeral, show Spec.numBytes 2 = 8 from rfl, show 2^8 = (256 : Nat) from rfl,
    show Spec.numBytes 256 = 8 from rfl, show 8 ≤ ctx.maxBytes by omega, h]

theorem byte_ok {slot : Nat} (hs : ∀ i, Closed (σ i)) (hx : Computes ctx (σ slot) n)
    (hb : ByteData.byte ctx p slot) : Computes ctx (fill σ p) (n % 256) := by
  simp only [ByteData.byte, Id.run, pure] at hb
  split at hb <;> try contradiction
  rename_i x m he
  split at hb <;> try contradiction
  rename_i a b hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨hx',ha⟩,hb⟩,hl⟩ := hb
  have hn := run_ok hs (by simp [holds]) hx' hx
  have hm := run_ok hs (by simp [holds]) hp
    (twoPowEight hl (const_num hs ha) (const_num hs hb))
  exact run_ok hs (by simp [holds]) he
    (op_ok .mod (x := .lit n) hn hm (by
      change numBytes (n % 256) ≤ _
      exact Nat.le_trans (Number.numBytes_mono (Nat.le_of_lt (Nat.mod_lt n (by decide))))
        (show numBytes 256 ≤ ctx.maxBytes from Nat.le_trans (by decide : numBytes 256 ≤ 64) hl)))

theorem add_ok (ht : Computes ctx t acc) (hs : Computes ctx s n)
    (h : numBytes (acc+n) ≤ ctx.maxBytes) :
    Gives (call ctx (.const ``Nat.add 0) [t,s]) (.nat (acc+n)) := by
  obtain ⟨i,hi⟩ := ht
  obtain ⟨j,hj⟩ := hs
  apply Gives.step
  refine ⟨max i j, fun k hk => ?_⟩
  simp only [call] at hi hj
  simp only [Spec.step, Spec.constant, Spec.primitive?, Spec.binary, hi k (by omega), hj k (by omega), bind, Option.bind]
  exact ite_eq_left h

end Lean.Kernel.Nbe.Soundness.NumericProof

namespace Lean.Kernel.Nbe.Soundness
open Machine Derive NumericProof

variable {ctx : Context} {n : Nat}

def Same (ctx : Context) (n : Nat) (ts : List Spec.Term) :=
  ∃ k, ∀ i ≥ k, Spec.sameData ctx.env (Spec.eval ctx.env ctx.maxBytes i) n ts ts = true

theorem Same.step {t : Spec.Term} {ts fields : List Spec.Term} {v : Spec.Value}
    (ht : Gives (call ctx t []) v) (hv : Spec.compareHead ctx.env v v = some (fields, fields))
    (h : Same ctx n (fields ++ ts)) : Same ctx (n+1) (t :: ts) := by
  obtain ⟨i,hi⟩ := ht
  obtain ⟨j,hj⟩ := h
  refine ⟨max i j, fun k hk => ?_⟩
  simp only [call] at hi
  simp only [Spec.sameData, hi k (by omega), hv]
  exact hj k (by omega)

theorem same_bytes {b : ByteArray} {i : Nat} (hc : ByteData.check ctx)
    (h : 5 * (b.size - i) ≤ n) : Same ctx (n+1) [.byteList b i] := by
  simp only [ByteData.check, Id.run, pure] at hc
  split at hc <;> try contradiction
  rename_i x p hx
  split at hc <;> try contradiction
  rename_i y q hy
  split at hc <;> try contradiction
  rename_i z r s hz
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨hd,hcons⟩,hx'⟩,hy'⟩,hz'⟩ := hc
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    by_cases hi : i < b.size
    · obtain ⟨m,rfl⟩ : ∃ m, n = m + 5 := ⟨n-5, by omega⟩
      let d := b[i].toNat
      let σ := fun _ : Nat => Spec.Term.lit (.natVal d)
      have hs : ∀ i, Closed (σ i) := fun _ _ _ => rfl
      have hh : Computes ctx (σ 3) d := .step ⟨0,fun _ _ => rfl⟩
      have val := byte_ok hs hh hd
      have hx := run_ok hs (by simp [holds]) hx ⟨0,fun _ _ => rfl⟩
      have hy := run_ok hs (by simp [holds]) hy ⟨0,fun _ _ => rfl⟩
      have hz := run_ok hs (by simp [holds]) hz ⟨0,fun _ _ => rfl⟩
      let t := fill σ (.app (.const ``UInt8.ofNat 0) (.hole 3))
      have ht : Gives (call ctx (.byteList b i) []) (.ctor ``List.cons [t, .byteList b (i+1)]) :=
        .step ⟨0, fun _ _ => by simp [Spec.step, hi, t, fill, σ, d]⟩
      refine Same.step (fields := [t,.byteList b (i+1)]) ht ?_ ?_
      · simp [Spec.compareHead, hcons]
      refine Same.step (fields := [fill σ p]) hx ?_ ?_
      · simp [Spec.compareHead, hx']
      refine Same.step (fields := [fill σ q]) hy ?_ ?_
      · simp [Spec.compareHead, hy']
      refine Same.step (fields := [fill σ r]) hz ?_ ?_
      · simp [Spec.compareHead, hz']
      refine Same.step (fields := []) val (by simp [Spec.compareHead]) ?_
      exact ih m (by omega) (i := i+1) (by omega)
    · have ht : Gives (call ctx (.byteList b i) []) (.ctor ``List.nil []) :=
        .step ⟨0, fun _ _ => by simp [Spec.step, hi]⟩
      exact Same.step (fields := []) ht (by simp [Spec.compareHead]) ⟨0,fun _ _ => by simp [Spec.sameData]⟩

end Lean.Kernel.Nbe.Soundness
