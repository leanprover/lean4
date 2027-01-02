module

public import Verif.Init.Data.Nat.Big.Ntt.Alg

/-! Polynomial evaluation and products in commutative semirings, and the coefficients of a number. -/

namespace Lean.Runtime.Big

open Lean.Grind

section
variable {α : Type} [CommSemiring α]

/-- `Σ_{t < n} f t x^t`. -/
@[expose] public def pev (f : Nat → α) (x : α) : Nat → α
  | 0 => 0
  | n + 1 => pev f x n + f n * x ^ n

/-- `Σ_{j < m, j ≤ t} A (t - j) B j`: coefficient `t` of the product, `B` of length `m`. -/
@[expose] public def pconv (A B : Nat → α) : Nat → Nat → α
  | 0, _ => 0
  | m + 1, t => pconv A B m t + (if m ≤ t then A (t - m) else 0) * B m

public theorem pev_congr {f g : Nat → α} (x : α) (n : Nat) (h : ∀ t, t < n → f t = g t) :
    pev f x n = pev g x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pev, pev, ih (fun t ht => h t (by lia)), h n (by lia)]

public theorem pev_add (f g : Nat → α) (x : α) (n : Nat) :
    pev (fun t => f t + g t) x n = pev f x n + pev g x n := by
  induction n with
  | zero => simp only [pev]; grind
  | succ n ih => simp only [pev, ih]; grind

public theorem pev_zero_tail (f : Nat → α) (x : α) (n K : Nat) (h : ∀ t, n ≤ t → f t = 0) :
    pev f x (n + K) = pev f x n := by
  induction K with
  | zero => rfl
  | succ K ih => rw [← Nat.add_assoc, pev, ih, h _ (by lia)]; grind

public theorem pev_shift (f : Nat → α) (c x : α) (m K : Nat) :
    pev (fun t => (if m ≤ t then f (t - m) else 0) * c) x (m + K) = c * x ^ m * pev f x K := by
  induction K with
  | zero =>
    rw [Nat.add_zero]
    have : pev (fun t => (if m ≤ t then f (t - m) else 0) * c) x m = pev (fun _ => (0 : α)) x m :=
      pev_congr x m fun t ht => by simp only [show ¬ m ≤ t by lia, ite_false]; grind
    rw [this]
    have z : ∀ n, pev (fun _ => (0 : α)) x n = 0 := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => rw [pev, ih]; grind
    rw [z]; simp only [pev]; grind
  | succ K ih =>
    rw [← Nat.add_assoc, pev, ih, pev]
    simp only [show m ≤ m + K by lia, ite_true, Nat.add_sub_cancel_left, Semiring.pow_add]
    grind

public theorem pev_pconv (A B : Nat → α) (x : α) (n N : Nat) (hA : ∀ t, n ≤ t → A t = 0) :
    ∀ m, n + m ≤ N + 1 → pev A x n * pev B x m = pev (pconv A B m) x N := by
  intro m
  induction m with
  | zero =>
    intro _
    have z : ∀ n, pev (pconv A B 0) x n = 0 := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => rw [pev, ih]; simp only [pconv]; grind
    rw [z]; simp only [pev]; grind
  | succ m ih =>
    intro hm
    have hs : pev (pconv A B (m + 1)) x N =
        pev (pconv A B m) x N + pev (fun t => (if m ≤ t then A (t - m) else 0) * B m) x N := by
      rw [← pev_add]; rfl
    rw [hs, ← ih (by lia)]
    rw [show N = m + (N - m) by lia, pev_shift, show N - m = n + (N - m - n) by lia,
      pev_zero_tail A x n _ hA]
    simp only [pev]
    grind

end

/-! ## Nat -/

public theorem pconv_le (A B : Nat → Nat) (M : Nat) (hA : ∀ t, A t ≤ M) (hB : ∀ t, B t ≤ M) (m t : Nat) :
    pconv A B m t ≤ m * (M * M) := by
  induction m with
  | zero => simp [pconv]
  | succ m ih =>
    simp only [pconv]
    have : (if m ≤ t then A (t - m) else 0) * B m ≤ M * M := by
      split
      · exact Nat.mul_le_mul (hA _) (hB _)
      · simp
    rw [Nat.succ_mul]; lia

/-- A number below `2^(b c)` is the sum of its `c` coefficients of `b` bits. -/
public theorem pev_coeffs (X b : Nat) : ∀ c, X % 2 ^ (b * c) = pev (fun i => X / 2 ^ (b * i) % 2 ^ b) (2 ^ b) c := by
  intro c
  induction c with
  | zero => simp [pev, Nat.mod_one]
  | succ c ih =>
    rw [pev, ← ih, ← Nat.pow_mul, Nat.mul_succ, Nat.pow_add]
    rw [Nat.mod_mul, Nat.mul_comm (2 ^ (b * c)) (X / 2 ^ (b * c) % 2 ^ b)]

end Lean.Runtime.Big
