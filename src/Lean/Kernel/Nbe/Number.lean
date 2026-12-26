/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import Init.ByCases
import Init.Data.Bool
import Init.Data.Nat.Bitwise.Lemmas
import Init.Data.Nat.Lemmas
import Init.Data.Int.Pow
import Init.Omega

/-!
Repeated arithmetic on large naturals can copy the same high limbs many times.
Keep an offset, a shift, a small divisor, or a multiplier and offset on the original
number. The latter representation handles digit accumulation such as `n * 10 + d`.
Every operation is specified by its effect on `Number.val`. The interpreter can
also check the size limit on a deferred result using `fits_eq`.
-/

namespace Lean.Kernel.Nbe

-- An upper bound, including the word used for small naturals.
@[inline] def numBytes (a : Nat) : Nat :=
  if a < 2^63 then 8 else (a.log2 / 64 + 1) * 8

inductive Number where
  | lit (n : Nat)
  | below (n k : Nat)
  | above (n k : Nat)
  | shr (n k : Nat)
  | shl (n k : Nat)
  | prod (n k a : Nat)
  | quot (n d : Nat)
  | succQuot (n d : Nat)

namespace Number

def val : Number → Nat
  | .lit n => n
  | .below n k => n - k
  | .above n k => n + k
  | .shr n k => n >>> k
  | .shl n k => n <<< k
  | .prod n k a => n * k + a
  | .quot n d => n / d
  | .succQuot n d => n / d + 1

@[inline] def base : Number → Nat
  | .lit n | .below n _ | .shr n _ | .quot n _ => n
  | .above n k => n+k
  | .shl n k => n <<< k
  | .prod n k a => n * k + a
  | .succQuot n d => if n > 0 && d > 1 then n else n / d + 1

theorem val_le_base (x : Number) : x.val ≤ x.base := by
  cases x with
  | lit => exact Nat.le_refl _
  | below => exact Nat.sub_le ..
  | above | shl | prod => exact Nat.le_refl _
  | shr => exact Nat.shiftRight_le ..
  | quot => exact Nat.div_le_self ..
  | succQuot n d =>
    simp only [base, val, Bool.and_eq_true, decide_eq_true_eq]
    split
    · rename_i h; exact Nat.div_lt_self h.1 h.2
    · exact Nat.le_refl _

theorem bytes_log2 (n : Nat) : numBytes n = (n.log2 / 64 + 1) * 8 := by
  unfold numBytes
  split
  · rename_i h
    by_cases hn : n = 0
    · simp [hn]
    · have := (Nat.log2_lt hn).2 h
      omega
  · rfl

theorem numBytes_mono {a b : Nat} (h : a ≤ b) : numBytes a ≤ numBytes b := by
  rw [bytes_log2, bytes_log2]
  by_cases ha : a = 0
  · simp [ha]; omega
  · have := (Nat.le_log2 (n := b) (k := a.log2) (by omega)).2
      (Nat.le_trans (Nat.log2_self_le ha) h)
    omega

-- An offset no larger than the original number can add at most one limb.
theorem numBytes_add {n k : Nat} (h : k ≤ n) : numBytes (n+k) ≤ numBytes n + 8 := by
  rw [bytes_log2, bytes_log2]
  by_cases hn : n+k = 0
  · simp [hn, Nat.log2_zero]
  · have hb : (n+k).log2 < n.log2+1+1 := by
      rw [Nat.log2_lt hn, Nat.pow_succ]
      have := Nat.lt_log2_self (n := n)
      omega
    omega

theorem log2_shl {n : Nat} (h : n ≠ 0) (k : Nat) : (n <<< k).log2 = n.log2 + k := by
  have hp := Nat.two_pow_pos k
  rw [Nat.shiftLeft_eq, Nat.log2_eq_iff (Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero h) hp))]
  rw [Nat.pow_add, Nat.add_right_comm n.log2 k 1, Nat.pow_add]
  exact ⟨Nat.mul_le_mul_right _ (Nat.log2_self_le h),
    Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self hp⟩

-- Compute the exact size without allocating the shifted limbs.
@[inline] def bytes (x : Number) : Nat :=
  match x with
  | .shl n k => if n == 0 then 8 else ((n.log2 + k) / 64 + 1) * 8
  | _ => numBytes x.val

theorem bytes_eq (x : Number) : x.bytes = numBytes x.val := by
  unfold bytes
  split
  · rename_i n k
    by_cases hn : n = 0
    · simp [hn, val, Nat.shiftLeft_eq, numBytes]
    · simp [hn, val, bytes_log2, log2_shl hn]
  · rfl

theorem numBytes_prod {n k a : Nat} (hk : k < 2^63) (ha : a < 2^63) :
    numBytes (n*k+a) ≤ numBytes n + 8 := by
  rw [bytes_log2, bytes_log2]
  by_cases hn : n*k+a = 0
  · simp [hn, Nat.log2_zero]
  · have hb : (n*k+a).log2 < n.log2 + 1 + 63 := by
      rw [Nat.log2_lt hn, Nat.pow_add]
      apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_right _ (Nat.lt_log2_self (n := n)))
      rw [Nat.succ_mul]
      exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left n (Nat.le_of_lt hk)) ha
    omega

-- Avoid forcing pending computations just to check the kernel's size limit.
@[inline] def fits (x : Number) (limit : Nat) : Bool :=
  match x with
  | .above n k => (k ≤ n && numBytes n + 8 ≤ limit) || numBytes (n+k) ≤ limit
  | .shl .. => x.bytes ≤ limit
  | .prod n k a =>
    (k < 2^63 && a < 2^63 && numBytes n + 8 ≤ limit) || numBytes (n*k+a) ≤ limit
  | _ => numBytes x.base ≤ limit || numBytes x.val ≤ limit

theorem fits_eq (x : Number) (limit : Nat) :
    x.fits limit = decide (numBytes x.val ≤ limit) := by
  unfold fits
  split
  · rw [val, Bool.or_eq_right_iff_imp]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact fun h => Nat.le_trans (numBytes_add h.1) h.2
  · rw [bytes_eq]
  · rw [val, Bool.or_eq_right_iff_imp]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact fun h => Nat.le_trans (numBytes_prod h.1.1 h.1.2) h.2
  · simp only [Bool.or_eq_right_iff_imp, decide_eq_true_eq]
    exact Nat.le_trans (numBytes_mono (val_le_base x))

-- Subtract the growth allowance from the limit. In particular this avoids
-- materializing a pending product on every shift of a digit accumulator.
def shiftTooBig (x : Number) (k limit : Nat) : Bool :=
  !(x.fits (limit - (k/8+1)))

theorem shiftTooBig_eq (x : Number) (k limit : Nat) :
    x.shiftTooBig k limit = decide (numBytes x.val + k/8 + 1 > limit) := by
  have h : 0 < numBytes x.val := by rw [bytes_log2]; omega
  rw [Bool.eq_iff_iff, shiftTooBig, Bool.not_eq_true', fits_eq, decide_eq_false_iff_not,
    decide_eq_true_eq]
  omega

def pred (x : Number) : Number :=
  match x with
  | .lit n => if n < 2^63 then .lit (n-1) else .below n 1
  | .below n k => .below n (k+1)
  | .above n k => if k > 0 then .above n (k-1) else .below n 1
  | .succQuot n d => .quot n d
  | _ => .lit (x.val - 1)

def succ (x : Number) : Number :=
  match x with
  | .lit n => if n < 2^63 then .lit (n+1) else .above n 1
  | .above n k => .above n (k+1)
  | .below n k =>
    if k == 1 && n > 0 then .lit n
    else if 0 < k && k ≤ n then .below n (k-1) else .lit (x.val+1)
  | .shl n k => if k < 63 then .prod n (2^k) 1 else .lit (x.val+1)
  | .prod n k a => .prod n k (a+1)
  | .quot n d => .succQuot n d
  | .shr n k => if k < 63 then .succQuot n (2^k) else .lit (x.val+1)
  | _ => .lit (x.val+1)

theorem val_pred (x : Number) : x.pred.val = x.val - 1 := by
  cases x <;> try rfl
  · simp only [pred]; split <;> rfl
  · simp only [pred]; split <;> simp [val] <;> omega

theorem val_succ (x : Number) : x.succ.val = x.val + 1 := by
  cases x <;> try rfl
  · simp only [succ]; split <;> rfl
  · simp only [succ]
    repeat' split
    all_goals simp_all [val] <;> omega
  · simp only [succ]
    split <;> simp [val, Nat.shiftRight_eq_div_pow]
  · simp only [succ]
    split <;> simp [val, Nat.shiftLeft_eq]

-- Repeated small decrements use one offset, even when the starting value is large.
def sub (x : Number) (d : Nat) : Number :=
  match x with
  | .lit n => if n < 2^63 || d ≥ 2^63 then .lit (n-d) else .below n d
  | .below n k => if d < 2^63 then .below n (k+d) else .lit (x.val-d)
  | .above n k =>
    if d ≤ k then .above n (k-d)
    else if d < 2^63 then .below n (d-k)
    else .lit (x.val-d)
  | _ => if d == 0 then x else .lit (x.val-d)

theorem val_sub (x : Number) (d : Nat) : (x.sub d).val = x.val - d := by
  cases x <;> simp only [sub]
  all_goals repeat' split
  all_goals simp_all [val, Nat.sub_sub] <;> omega

def add (x y : Number) : Number :=
  match x, y with
  | .lit n, .lit d =>
    if n < 2^63 then
      if d < 2^63 then .lit (n+d) else .above d n
    else if d < 2^63 then .above n d else .lit (n+d)
  | .above n k, .lit d | .lit d, .above n k =>
    if d < 2^63 then .above n (k+d) else .lit (x.val+y.val)
  | .below n k, .lit d | .lit d, .below n k =>
    if k ≤ n then
      if d = k then .lit n else if d ≤ k then .below n (k-d) else .above n (d-k)
    else .lit d
  | .prod n k a, .lit d | .lit d, .prod n k a =>
    if d < 2^63 then .prod n k (a+d) else .lit (x.val+y.val)
  | .shl n k, .lit d | .lit d, .shl n k =>
    if k < 63 && d < 2^63 then .prod n (2^k) d else .lit (x.val+y.val)
  | _, _ => .lit (x.val+y.val)

theorem val_add (x y : Number) : (x.add y).val = x.val + y.val := by
  unfold add
  split <;> try rfl
  all_goals repeat' split
  all_goals simp only [val, Nat.shiftLeft_eq] <;> omega

-- Keep a one-word multiplier and offset while accumulating digits.
def times (x : Number) (d : Nat) : Number :=
  match x with
  | .prod n k a =>
    if k < 2^63 && a < 2^63 && k*d < 2^63 && a*d < 2^63 then .prod n (k*d) (a*d)
    else .prod x.val d 0
  | _ => .prod x.val d 0

theorem val_times (x : Number) (d : Nat) : (x.times d).val = x.val * d := by
  cases x <;> try rfl
  simp only [times]
  split <;> simp [val, Nat.add_mul, Nat.mul_assoc]

def shiftLeft (x : Number) (k : Nat) : Number :=
  match x with
  | .lit n => if n < 2^63 && k < 63 then .lit (n <<< k) else .shl n k
  | .shl n j => if j+k ≤ 0xffffffff then .shl n (j+k) else .lit (x.val <<< k)
  | .prod .. => if k < 63 then x.times (2^k) else .shl x.val k
  | _ => .shl x.val k

theorem val_shiftLeft (x : Number) (k : Nat) : (x.shiftLeft k).val = x.val <<< k := by
  cases x <;> try rfl
  · simp only [shiftLeft]; split <;> rfl
  · simp only [shiftLeft]; split <;> first | rfl | exact Nat.shiftLeft_add ..
  · simp only [shiftLeft]
    split
    · rw [val_times, Nat.shiftLeft_eq]
    · rfl

-- Defer small factors so that at least two digits can share one multiplier.
-- Powers of two only need a shift count.
def scale (x : Number) (d : Nat) : Number :=
  if d == 0 then .lit 0
  else if d == 1 then x
  else if d ≥ 2^63 then .lit (x.val * d)
  else if 2^d.log2 == d then x.shiftLeft d.log2
  else if d ≥ 2^31 then .lit (x.val * d)
  else x.times d

theorem val_scale (x : Number) (d : Nat) : (x.scale d).val = x.val * d := by
  unfold scale
  split
  · rename_i h; simp [beq_iff_eq.mp h, val]
  split
  · rename_i h; simp [beq_iff_eq.mp h]
  split
  · rfl
  split
  · rename_i h; rw [val_shiftLeft, Nat.shiftLeft_eq, beq_iff_eq.mp h]
  split
  · rfl
  · exact val_times ..

def mul (x y : Number) : Number :=
  match x, y with
  | .lit n, .lit m =>
    if n < 2^63 then
      if m < 2^63 then .lit (n*m) else y.scale n
    else x.scale m
  | _, .lit m => x.scale m
  | .lit n, _ => y.scale n
  | _, _ => .lit (x.val*y.val)

theorem val_mul (x y : Number) : (x.mul y).val = x.val * y.val := by
  unfold mul
  split <;> try rfl
  all_goals repeat' split
  all_goals first | rfl | rw [val_scale]
  all_goals first | rfl | exact Nat.mul_comm ..

-- Mask a wide dividend when extracting the low bits of a word.
def mod (x : Number) (d : Nat) : Nat :=
  let n := x.val
  if n < d then n
  else if n < 2^63 || d.log2 > 256 then n % d
  else if d == 2^d.log2 then n &&& (d-1)
  else n % d

theorem mod_eq (x : Number) (d : Nat) : x.mod d = x.val % d := by
  unfold mod
  dsimp only
  split
  · exact (Nat.mod_eq_of_lt (by assumption)).symm
  split
  · rfl
  split
  · rename_i h
    rw [beq_iff_eq.mp h, Nat.and_two_pow_sub_one_eq_mod]
  · rfl

def shiftRight (x : Number) (k : Nat) : Number :=
  match x with
  | .lit n => if n < 2^63 then .lit (n >>> k) else .shr n k
  | .shr n j => .shr n (j+k)
  | .shl n j => if k ≤ j then .shl n (j-k) else .shr n (k-j)
  | .quot n d =>
    if k < 63 && d < 2^63 && d*2^k < 2^63 then .quot n (d*2^k) else .lit (x.val >>> k)
  | _ => .lit (x.val >>> k)

theorem val_shiftRight (x : Number) (k : Nat) : (x.shiftRight k).val = x.val >>> k := by
  cases x <;> try rfl
  · simp only [shiftRight]; split <;> rfl
  · exact Nat.shiftRight_add ..
  · rename_i n j
    simp only [shiftRight]
    split
    · rename_i h
      simp only [val]
      rw [← Nat.shiftLeft_shiftRight (n <<< (j-k)) k, ← Nat.shiftLeft_add, Nat.sub_add_cancel h]
    · rename_i h
      simp only [val]
      conv => rhs; rw [← Nat.add_sub_of_le (Nat.le_of_not_ge h), Nat.shiftRight_add,
        Nat.shiftLeft_shiftRight]
  · simp only [shiftRight]
    split <;> simp [val, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]

@[inline] def smallBase : Number → Bool
  | .lit n | .below n _ | .shr n _ | .quot n _ => n < 2^63
  | _ => false

-- Bound the accumulated divisor to one word. Switch to a shift for powers of two.
def div (x : Number) (d : Nat) : Number :=
  if d == 2 then x.shiftRight 1
  else if d == 1 then x
  else if d == 0 then .lit 0
  else if x.smallBase || d ≥ 2^63 then .lit (x.val / d)
  else if 2^d.log2 == d then x.shiftRight d.log2
  else match x with
    | .lit n => .quot n d
    | .shr n k =>
      if k < 63 && 2^k*d < 2^63 then .quot n (2^k*d) else .quot x.val d
    | .quot n k =>
      if k < 2^63 && k*d < 2^63 then .quot n (k*d) else .quot x.val d
    | _ => .quot x.val d

theorem val_div (x : Number) (d : Nat) : (x.div d).val = x.val / d := by
  unfold div
  split
  · rename_i h; rw [val_shiftRight, Nat.shiftRight_eq_div_pow, beq_iff_eq.mp h]
  split
  · rename_i h; simp [beq_iff_eq.mp h]
  split
  · rename_i h; simp [beq_iff_eq.mp h, val]
  split
  · rfl
  split
  · rename_i hd
    rw [val_shiftRight, Nat.shiftRight_eq_div_pow, beq_iff_eq.mp hd]
  · cases x <;> try rfl
    all_goals simp only; split <;> simp [val, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]

def leDiv (a n d : Nat) : Bool :=
  if d == 0 then a == 0
  else if a < 2^63 && d < 2^63 then a*d ≤ n
  else a ≤ n / d

theorem leDiv_eq (a n d : Nat) : leDiv a n d = decide (a ≤ n / d) := by
  unfold leDiv
  split
  · rename_i h
    rw [Bool.eq_iff_iff]; simp [beq_iff_eq.mp h]
  · rename_i h
    have hd : 0 < d := Nat.pos_of_ne_zero (fun e => h (beq_iff_eq.mpr e))
    split <;> simp [Nat.le_div_iff_mul_le hd]

def leFrom (a : Nat) (x : Number) : Bool :=
  match x with
  | .lit n => a ≤ n
  | .below n k => a == 0 || a + k ≤ n
  | .above n k => a - k ≤ n
  | .shl n _ => a ≤ n || a ≤ x.val
  | .prod n k _ => (k > 0 && a ≤ n) || a ≤ x.val
  | .quot n d => leDiv a n d
  | .succQuot n d => leDiv (a-1) n d
  | .shr n k =>
    if a == 0 then true
    else if n == 0 then false
    else if a.log2 + k < n.log2 then true
    else a ≤ x.val

theorem leFrom_eq (a : Nat) (x : Number) : leFrom a x = decide (a ≤ x.val) := by
  cases x with
  | lit => rfl
  | below =>
    rw [Bool.eq_iff_iff]
    simp only [leFrom, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    rw [val]
    omega
  | above =>
    rw [Bool.eq_iff_iff]
    rw [val, leFrom, decide_eq_true_eq, decide_eq_true_eq, Nat.sub_le_iff_le_add]
  | shl n k =>
    simp only [leFrom, Bool.or_eq_right_iff_imp, decide_eq_true_eq, val, Nat.shiftLeft_eq]
    exact fun h => Nat.le_trans h (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  | prod n k _ =>
    simp only [leFrom, Bool.or_eq_right_iff_imp, Bool.and_eq_true, decide_eq_true_eq, val]
    intro h
    have := Nat.le_trans h.2 (Nat.le_mul_of_pos_right n h.1)
    exact decide_eq_true (Nat.le_trans this (Nat.le_add_right ..))
  | quot => exact leDiv_eq ..
  | succQuot =>
    rw [Bool.eq_iff_iff]
    simp only [leFrom, leDiv_eq, decide_eq_true_eq]
    exact Nat.sub_le_iff_le_add
  | shr n k =>
    simp only [leFrom, val]
    split
    · rename_i h
      simp [beq_iff_eq.mp h]
    · rename_i ha
      split
      · rename_i hn
        simp [beq_iff_eq.mp hn, Nat.shiftRight_eq_div_pow, show a ≠ 0 by simpa using ha]
      · rename_i hn
        split
        · rename_i hl
          have h := Nat.le_trans
            (Nat.mul_le_mul_right (2^k) (Nat.le_of_lt (Nat.lt_log2_self (n := a))))
            (show 2^(a.log2 + 1) * 2^k ≤ n by
              rw [← Nat.pow_add, ← Nat.le_log2 (by simpa using hn)]
              omega)
          simp [Nat.shiftRight_eq_div_pow, Nat.le_div_iff_mul_le (Nat.two_pow_pos k), h]
        · rfl

def equalLit (x : Number) (n : Nat) : Bool :=
  if n < 2^63 then x.leFrom n && !(x.leFrom (n+1)) else x.val == n

theorem equalLit_eq (x : Number) (n : Nat) : x.equalLit n = (x.val == n) := by
  unfold equalLit
  split
  · rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, leFrom_eq, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, beq_iff_eq]
    omega
  · rfl

def equal (x y : Number) : Bool :=
  match x, y with
  | .lit n, .lit m => n == m
  | .lit n, _ => y.equalLit n
  | _, .lit n => x.equalLit n
  | _, _ => x.val == y.val

theorem equal_eq (x y : Number) : x.equal y = (x.val == y.val) := by
  unfold equal
  split <;> try rfl
  · rw [equalLit_eq, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, eq_comm]; rfl
  · rw [equalLit_eq]; rfl

def ble (x y : Number) : Bool :=
  match x, y with
  | .lit n, _ => y.leFrom n
  | _, .lit n => !(x.leFrom (n+1))
  | _, _ => x.val ≤ y.val

theorem ble_eq (x y : Number) : x.ble y = decide (x.val ≤ y.val) := by
  unfold ble
  split
  · exact leFrom_eq _ _
  · rw [Bool.eq_iff_iff]
    simp only [leFrom_eq, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    conv => rhs; rw [val]
    omega
  · rfl

end Number
end Lean.Kernel.Nbe
