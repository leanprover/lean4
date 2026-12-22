module

import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Wide
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
public import Verif.Init.Data.Nat.Big.Pow

/-! Correctness of decimal conversion. -/

namespace Lean.Runtime.Big


/-! ## Correctness of parsing -/

/-- The value of the decimal digits among the bytes `b[lo, lo + k)`. -/
@[expose] public def decRange (b : ByteArray) (lo : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    if ('0'.toUInt8 ≤ b[lo + k]! && b[lo + k]! ≤ '9'.toUInt8) = true then
      decRange b lo k * 10 + (b[lo + k]!.toNat - 48)
    else decRange b lo k

public theorem decRange_lt (b : ByteArray) (lo k : Nat) : decRange b lo k < 10 ^ k := by
  induction k with
  | zero => simp [decRange]
  | succ k ih =>
    simp only [decRange]
    split
    · next h =>
      have : b[lo + k]!.toNat ≤ 57 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact UInt8.le_iff_toNat_le.mp h.2
      rw [Nat.pow_succ]; lia
    · rw [Nat.pow_succ]; lia

/-- All bytes of `b[lo, lo + len)` are decimal digits. -/
@[expose] public def AllDigits (b : ByteArray) (lo len : Nat) : Prop :=
  ∀ k, k < len → ('0'.toUInt8 ≤ b[lo + k]! && b[lo + k]! ≤ '9'.toUInt8) = true

/-- Splitting a range of digits into a high part and the `L` low digits. -/
public theorem decRange_add (b : ByteArray) (lo m L : Nat) (h : AllDigits b (lo + m) L) :
    decRange b lo (m + L) = decRange b lo m * 10 ^ L + decRange b (lo + m) L := by
  induction L with
  | zero => simp [decRange]
  | succ L ih =>
    have hd := h L (by lia)
    rw [← Nat.add_assoc, decRange, decRange, ← Nat.add_assoc lo m L, ite_eq_left hd, ite_eq_left hd,
      ih (fun k hk => h k (by lia)), Nat.pow_succ]
    generalize decRange b lo m = x
    generalize decRange b (lo + m) L = y
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (10 ^ L) 10, ← Nat.mul_assoc, Nat.add_assoc]

public theorem pow10_spec (n acc : UInt32) (h : acc.toNat * 10 ^ n.toNat < 2 ^ 32) :
    (pow10 n acc).toNat = acc.toNat * 10 ^ n.toNat := by
  fun_induction pow10 n acc with
  | case1 acc => simp
  | case2 n acc h0 ih =>
    have hn : n.toNat ≠ 0 := fun h' => h0 (UInt32.toNat_inj.mp (by simpa using h'))
    have hn1 : (n - 1).toNat = n.toNat - 1 := by
      rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by simp; lia))]; simp
    have hpow : 10 ^ n.toNat = 10 * 10 ^ (n.toNat - 1) := by
      have e : n.toNat = (n.toNat - 1) + 1 := by lia
      conv => lhs; rw [e]
      rw [Nat.pow_succ, Nat.mul_comm]
    have hacc : (acc * 10).toNat = acc.toNat * 10 := by
      rw [UInt32.toNat_mul]
      have : acc.toNat * 10 ≤ acc.toNat * 10 ^ n.toNat := by
        rw [hpow]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by lia)))
      exact Nat.mod_eq_of_lt (by simp; lia)
    rw [ih (by rw [hacc, hn1, Nat.mul_assoc, ← hpow]; exact h), hacc, hn1, Nat.mul_assoc, ← hpow]

/-- The loop invariant: the digits so far are `acc` followed by the `ndig` digits of `chunk`. -/
public structure DecimalState.Inv (st : DecimalState) (v : Nat) : Prop where
  val : st.acc.val * 10 ^ st.ndig.toNat + st.chunk.toNat = v
  ndig : st.ndig.toNat < 9
  chunk : st.chunk.toNat < 10 ^ st.ndig.toNat
  norm : st.acc.IsNorm

public theorem ofDecimalStep_spec (st : DecimalState) (b : ByteArray) (lo k : Nat)
    (hst : st.Inv (decRange b lo k)) (hok : (ofDecimalStep st b[lo + k]!).ok) :
    (ofDecimalStep st b[lo + k]!).get.Inv (decRange b lo (k + 1)) := by
  obtain ⟨hv, hn, hc, ha⟩ := hst
  revert hok
  unfold ofDecimalStep
  simp only [decRange]
  split
  · next hd =>
    have hd' := hd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hd'
    have h48 : 48 ≤ b[lo + k]!.toNat := UInt8.le_iff_toNat_le.mp hd'.1
    have h57 : b[lo + k]!.toNat ≤ 57 := UInt8.le_iff_toNat_le.mp hd'.2
    have hc8 : st.chunk.toNat < 10 ^ 8 :=
      Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by lia) (by lia))
    have hch : (st.chunk * 10 + (b[lo + k]! - '0'.toUInt8).toUInt32).toNat =
        st.chunk.toNat * 10 + (b[lo + k]!.toNat - 48) := by
      have e : (b[lo + k]! - '0'.toUInt8).toNat = b[lo + k]!.toNat - 48 := by
        rw [UInt8.toNat_sub_of_le _ _ hd'.1]; rfl
      rw [UInt32.toNat_add, UInt32.toNat_mul, UInt8.toNat_toUInt32, e]
      simp only [show (10 : UInt32).toNat = 10 from rfl]
      have : (10 : Nat) ^ 8 = 100000000 := rfl
      rw [Nat.mod_eq_of_lt (show st.chunk.toNat * 10 < 2 ^ 32 by lia), Nat.mod_eq_of_lt (by lia)]
    split
    · next h9 =>
      simp only [Res.bind_get, Res.bind_ok, Res.pure_get]
      intro ⟨hok, _⟩
      have h9' : st.ndig.toNat = 8 := by
        have := congrArg UInt32.toNat (beq_iff_eq.mp h9)
        rw [UInt32.toNat_add] at this; simp at this; lia
      obtain ⟨v, nm⟩ := val_mulAddSmall st.acc 1000000000
        (st.chunk * 10 + (b[lo + k]! - '0'.toUInt8).toUInt32).toUInt64 hok
      refine ⟨?_, by simp, by simp, nm⟩
      simp only [UInt32.toNat_zero, Nat.pow_zero, Nat.mul_one, Nat.add_zero]
      rw [v, UInt32.toNat_toUInt64, hch, ← hv, h9']
      simp only [show (1000000000 : UInt64).toNat = 1000000000 from rfl]
      lia
    · next h9 =>
      intro _
      simp only [Res.pure_get]
      have h9' : st.ndig.toNat + 1 ≠ 9 := fun h' => h9 (beq_iff_eq.mpr (UInt32.toNat_inj.mp (by
        rw [UInt32.toNat_add]; simp; lia)))
      have hn1 : (st.ndig + 1).toNat = st.ndig.toNat + 1 := by rw [UInt32.toNat_add]; simp; lia
      refine ⟨?_, by simp only [hn1]; lia, ?_, ha⟩
      · simp only [hn1, hch, Nat.pow_succ]
        rw [← hv]; grind
      · simp only [hn1, hch, Nat.pow_succ]; lia
  · intro _
    exact ⟨hv, hn, hc, ha⟩

public theorem ofDecimalStep_ok (st : DecimalState) (b : ByteArray) (lo k : Nat)
    (hst : st.Inv (decRange b lo k)) (hfit : (k + 2) * 8 ≤ maxBytes) :
    (ofDecimalStep st b[lo + k]!).ok := by
  obtain ⟨hv, hn, hc, ha⟩ := hst
  have hacc : st.acc.val ≤ decRange b lo k := by
    rw [← hv]; exact Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by lia)))
      (Nat.le_add_right _ _)
  unfold ofDecimalStep
  split
  · split
    · simp only [Res.bind_ok, Res.pure_ok, and_true]
      have hsz : st.acc.n ≤ k := st.acc.n_le_of_val_lt ha k (Nat.lt_of_le_of_lt hacc
        (Nat.lt_of_lt_of_le (decRange_lt b lo k) (by
          rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide) k)))
      exact mulAddSmall_ok _ _ _ (by lia)
    · trivial
  · trivial

public theorem ofDecimalLoop_spec (b : ByteArray) (stop lo : Nat) (hstop : stop ≤ b.size)
    (i : Nat) (st : DecimalState) (hlo : lo ≤ i) (hi : i ≤ stop)
    (hst : st.Inv (decRange b lo (i - lo))) (hok : (ofDecimalLoop b stop i st).ok) :
    (ofDecimalLoop b stop i st).get.Inv (decRange b lo (stop - lo)) := by
  fun_induction ofDecimalLoop b stop i st with
  | case1 i st h ih =>
    simp only [Res.bind_get, Res.bind_ok] at hok ⊢
    have hi' : lo + (i - lo) = i := by lia
    have hs := ofDecimalStep_spec st b lo (i - lo) hst
      (by rw [hi', getElem!_pos b i h.2]; exact hok.1)
    rw [hi', getElem!_pos b i h.2, show i - lo + 1 = i + 1 - lo by lia] at hs
    exact ih _ (by lia) (by lia) hs hok.2
  | case2 i st h => rw [show i = stop by have := hstop; lia] at hst; exact hst

public theorem ofDecimalLoop_ok (b : ByteArray) (stop lo : Nat)
    (hfit : (stop - lo + 2) * 8 ≤ maxBytes) (i : Nat) (st : DecimalState) (hlo : lo ≤ i)
    (hi : i ≤ stop) (hst : st.Inv (decRange b lo (i - lo))) :
    (ofDecimalLoop b stop i st).ok := by
  fun_induction ofDecimalLoop b stop i st with
  | case1 i st h ih =>
    simp only [Res.bind_ok]
    have hi' : lo + (i - lo) = i := by lia
    have hok := ofDecimalStep_ok st b lo (i - lo) hst (by lia)
    have hs := ofDecimalStep_spec st b lo (i - lo) hst hok
    rw [hi', getElem!_pos b i h.2] at hok hs
    rw [show i - lo + 1 = i + 1 - lo by lia] at hs
    exact ⟨hok, ih _ (by lia) (by lia) hs⟩
  | case2 i st h => trivial

/-- `ofDigits` computes the value of the decimal digits among the bytes `b[lo, lo + len)`. -/
public theorem ofDigits_spec (b : ByteArray) (lo len : Nat) (hlen : lo + len ≤ b.size)
    (hok : (ofDigits b lo len).ok) :
    (ofDigits b lo len).get.val = decRange b lo len ∧ (ofDigits b lo len).get.IsNorm := by
  unfold ofDigits at *
  simp only [Res.bind_get, Res.bind_ok] at *
  obtain ⟨hok1, hok2⟩ := hok
  obtain ⟨hv, hn, hc, ha⟩ := ofDecimalLoop_spec b (lo + len) lo hlen lo ⟨BigNat.empty, 0, 0⟩
    (Nat.le_refl _) (by lia) ⟨by simp [decRange], by simp, by simp, BigNat.isNorm_empty⟩ hok1
  rw [show lo + len - lo = len by lia] at hv
  generalize (ofDecimalLoop b (lo + len) lo ⟨BigNat.empty, 0, 0⟩).get = st at hv hn hc ha hok2 ⊢
  have hp : (pow10 st.ndig 1).toNat = 10 ^ st.ndig.toNat := by
    rw [pow10_spec _ _ (by
      simp only [UInt32.toNat_one, Nat.one_mul]
      exact Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) hn) (by decide))]
    simp
  obtain ⟨v, nm⟩ := val_mulAddSmall st.acc (pow10 st.ndig 1).toUInt64 st.chunk.toUInt64 hok2
  exact ⟨by rw [v, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64, hp, hv], nm⟩

/-- `ofDigits` does not run out of memory if twice `len` fits into `maxBytes`. -/
public theorem ofDigits_ok (b : ByteArray) (lo len : Nat) (hlen : lo + len ≤ b.size)
    (hfit : (len + 2) * 8 ≤ maxBytes) : (ofDigits b lo len).ok := by
  unfold ofDigits
  simp only [Res.bind_ok]
  have hinv : DecimalState.Inv ⟨BigNat.empty, 0, 0⟩ (decRange b lo (lo - lo)) :=
    ⟨by simp [decRange], by simp, by simp, BigNat.isNorm_empty⟩
  have hok1 := ofDecimalLoop_ok b (lo + len) lo (by lia) lo ⟨BigNat.empty, 0, 0⟩
    (Nat.le_refl _) (by lia) hinv
  obtain ⟨hv, -, -, ha⟩ := ofDecimalLoop_spec b (lo + len) lo hlen lo ⟨BigNat.empty, 0, 0⟩
    (Nat.le_refl _) (by lia) hinv hok1
  refine ⟨hok1, ?_⟩
  rw [show lo + len - lo = len by lia] at hv
  generalize (ofDecimalLoop b (lo + len) lo ⟨BigNat.empty, 0, 0⟩).get = st at hv ha ⊢
  have hacc : st.acc.val ≤ decRange b lo len := by
    rw [← hv]; exact Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by lia)))
      (Nat.le_add_right _ _)
  have hsz : st.acc.n ≤ len := st.acc.n_le_of_val_lt ha _ (Nat.lt_of_le_of_lt hacc
    (Nat.lt_of_lt_of_le (decRange_lt _ _ _) (by
      rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide) _)))
  exact mulAddSmall_ok _ _ _ (by lia)


/-! ## Parsing 38 digits at a time -/

public theorem ten19_toNat : ten19.toNat = 10 ^ 19 := rfl

public theorem AllDigits.sub {b : ByteArray} {lo len : Nat} (h : AllDigits b lo len) (o k : Nat)
    (hk : o + k ≤ len) : AllDigits b (lo + o) k :=
  fun j hj => by rw [Nat.add_assoc]; exact h (o + j) (by lia)

public theorem digit_byte (b : ByteArray) (i : Nat)
    (h : ('0'.toUInt8 ≤ b[i]! && b[i]! ≤ '9'.toUInt8) = true) :
    (b[i]! - 48).toUInt64.toNat = b[i]!.toNat - 48 ∧ 48 ≤ b[i]!.toNat ∧ b[i]!.toNat ≤ 57 := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 := UInt8.le_iff_toNat_le.mp h.1
  have h2 := UInt8.le_iff_toNat_le.mp h.2
  have e1 : '0'.toUInt8.toNat = 48 := rfl
  have e2 : '9'.toUInt8.toNat = 57 := rfl
  rw [e1] at h1; rw [e2] at h2
  refine ⟨?_, h1, h2⟩
  rw [UInt8.toNat_toUInt64, UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by simpa using h1))]
  rfl

public theorem decRange_one (b : ByteArray) (i : Nat)
    (h : ('0'.toUInt8 ≤ b[i]! && b[i]! ≤ '9'.toUInt8) = true) :
    decRange b i 1 = b[i]!.toNat - 48 := by
  simp [decRange, h]

public theorem decRange_succ_left (b : ByteArray) (i k : Nat) (hd : AllDigits b i (k + 1)) :
    decRange b i (k + 1) = (b[i]!.toNat - 48) * 10 ^ k + decRange b (i + 1) k := by
  rw [Nat.add_comm k 1, decRange_add b i 1 k (AllDigits.sub hd 1 k (by lia)),
    decRange_one b i (by simpa using hd 0 (by lia))]

public theorem readDigits_spec (b : ByteArray) (k : Nat) :
    ∀ (i : Nat) (acc : UInt64), AllDigits b i k → acc.toNat * 10 ^ k + decRange b i k < 2 ^ 64 →
      (readDigits b i k acc).toNat = acc.toNat * 10 ^ k + decRange b i k := by
  induction k with
  | zero => intro i acc _ _; simp [readDigits, decRange]
  | succ k ih =>
    intro i acc hd hb
    have hi := hd 0 (by lia)
    simp only [Nat.add_zero] at hi
    obtain ⟨d1, d2, d3⟩ := digit_byte b i hi
    rw [decRange_succ_left b i k hd] at hb ⊢
    have hX : 1 ≤ 10 ^ k := Nat.pow_pos (by decide)
    have hR := decRange_lt b (i + 1) k
    generalize hD : b[i]!.toNat - 48 = D at *
    have e : (acc.toNat * 10 + D) * 10 ^ k = acc.toNat * 10 ^ (k + 1) + D * 10 ^ k := by
      rw [Nat.pow_succ]; grind
    have hacc : (acc * 10 + (b[i]! - 48).toUInt64).toNat = acc.toNat * 10 + D := by
      rw [UInt64.toNat_add, UInt64.toNat_mul, d1]
      have : acc.toNat * 10 + D ≤ (acc.toNat * 10 + D) * 10 ^ k := Nat.le_mul_of_pos_right _ hX
      simp only [UInt64.reduceToNat]
      rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
    rw [readDigits, ih (i + 1) _ (AllDigits.sub hd 1 k (by lia))
      (by rw [hacc]; lia), hacc]
    lia

public theorem read4_spec (b : ByteArray) (i : Nat) (hd : AllDigits b i 4) :
    (read4 b i).toNat = decRange b i 4 := by
  have h0 := hd 0 (by lia); have h1 := hd 1 (by lia)
  have h2 := hd 2 (by lia); have h3 := hd 3 (by lia)
  simp only [Nat.add_zero] at h0
  obtain ⟨a0, b0, c0⟩ := digit_byte b _ h0
  obtain ⟨a1, b1, c1⟩ := digit_byte b _ h1
  obtain ⟨a2, b2, c2⟩ := digit_byte b _ h2
  obtain ⟨a3, b3, c3⟩ := digit_byte b _ h3
  simp only [decRange, h0, h1, h2, h3, Nat.add_zero, ↓reduceIte]
  simp only [read4, UInt64.toNat_add, UInt64.toNat_mul, a0, a1, a2, a3, UInt64.reduceToNat]
  lia

public theorem read19_spec (b : ByteArray) (i : Nat) (hd : AllDigits b i 19) :
    (read19 b i).toNat = decRange b i 19 := by
  have r0 := read4_spec b i (AllDigits.sub hd 0 4 (by lia))
  have r4 := read4_spec b (i + 4) (AllDigits.sub hd 4 4 (by lia))
  have r8 := read4_spec b (i + 8) (AllDigits.sub hd 8 4 (by lia))
  have r12 := read4_spec b (i + 12) (AllDigits.sub hd 12 4 (by lia))
  have e8 := decRange_add b i 4 4 (AllDigits.sub hd 4 4 (by lia))
  have e12 := decRange_add b i 8 4 (AllDigits.sub hd 8 4 (by lia))
  have e16 := decRange_add b i 12 4 (AllDigits.sub hd 12 4 (by lia))
  have e19 := decRange_add b i 16 3 (AllDigits.sub hd 16 3 (by lia))
  have l4 := decRange_lt b i 4; have l8 := decRange_lt b i 8
  have l12 := decRange_lt b i 12; have l16 := decRange_lt b i 16
  have l4' := decRange_lt b (i + 4) 4; have l8' := decRange_lt b (i + 8) 4
  have l12' := decRange_lt b (i + 12) 4; have l3 := decRange_lt b (i + 16) 3
  simp only [Nat.reducePow, Nat.reduceAdd] at *
  unfold read19
  dsimp only
  have s8 : (read4 b i * 10000 + read4 b (i + 4)).toNat = decRange b i 8 := by
    rw [UInt64.toNat_add, UInt64.toNat_mul, r0, r4]; simp only [UInt64.reduceToNat]; lia
  have s12 : ((read4 b i * 10000 + read4 b (i + 4)) * 10000 + read4 b (i + 8)).toNat =
      decRange b i 12 := by
    rw [UInt64.toNat_add, UInt64.toNat_mul, s8, r8]; simp only [UInt64.reduceToNat]; lia
  have s16 : (((read4 b i * 10000 + read4 b (i + 4)) * 10000 + read4 b (i + 8)) * 10000 +
      read4 b (i + 12)).toNat = decRange b i 16 := by
    rw [UInt64.toNat_add, UInt64.toNat_mul, s12, r12]; simp only [UInt64.reduceToNat]; lia
  rw [readDigits_spec b 3 _ _ (AllDigits.sub hd 16 3 (by lia)) (by rw [s16]; simp; lia), s16]
  simp; lia

/-- The two digits of `hi * 10^19 + lo`. -/
public theorem toNat_c0_c1 (hi lo : UInt64) (hh : hi.toNat < 10 ^ 19) :
    (hi * ten19 + lo).toNat +
        (UInt64.mulHi hi ten19 + (if hi * ten19 + lo < lo then 1 else 0)).toNat * 2 ^ 64 =
      hi.toNat * 10 ^ 19 + lo.toNat := by
  have hp := UInt64.toNat_mulHi_mul_add hi ten19
  rw [ten19_toNat] at hp
  have hm : (UInt64.mulHi hi ten19).toNat < 2 ^ 63 := by
    rw [UInt64.toNat_mulHi, ten19_toNat, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)]
    have h1 : hi.toNat * 10 ^ 19 < 10 ^ 19 * 10 ^ 19 := Nat.mul_lt_mul_of_pos_right hh (by decide)
    have h2 : (10 : Nat) ^ 19 * 10 ^ 19 < 2 ^ 63 * 2 ^ 64 := by decide +kernel
    exact Nat.lt_trans h1 h2
  have hl := lo.toNat_lt
  have hml := (hi * ten19).toNat_lt
  rw [UInt64.toNat_add (UInt64.mulHi hi ten19), toNat_ite_01, UInt64.toNat_add]
  by_cases hc : hi * ten19 + lo < lo
  · rw [ite_eq_left hc]
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at hc
    have : (2 : Nat) ^ 63 < 2 ^ 64 := by decide +kernel
    rw [Nat.mod_eq_of_lt (a := (UInt64.mulHi hi ten19).toNat + 1) (by lia)]
    lia
  · rw [ite_eq_right hc]
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at hc
    have : (2 : Nat) ^ 63 < 2 ^ 64 := by decide +kernel
    rw [Nat.add_zero, Nat.mod_eq_of_lt (a := (UInt64.mulHi hi ten19).toNat) (by lia)]
    lia

public theorem ten38_toNat : ten38Lo.toNat + ten38Hi.toNat * 2 ^ 64 = 10 ^ 38 := by decide +kernel

public theorem mulAdd38Loop_spec (A : BigNat) (K₀ : Nat) (a : BigNat) (len : USize) (hlen) (i : USize)
    (hi) (c0 c1 : UInt64)
    (hfr : ∀ j, i.toNat ≤ j → j < len.toNat → a.digit j = A.digit j)
    (hinv : a.valUpTo i.toNat + (c0.toNat + c1.toNat * 2 ^ 64) * 2 ^ (64 * i.toNat) =
      A.valUpTo i.toNat * 10 ^ 38 + K₀) :
    (mulAdd38Loop a len hlen i hi c0 c1).valUpTo (len.toNat + 2) = A.valUpTo len.toNat * 10 ^ 38 + K₀ ∧
      ∀ j, len.toNat + 2 ≤ j → (mulAdd38Loop a len hlen i hi c0 c1).digit j = a.digit j := by
  fun_induction mulAdd38Loop a len hlen i hi c0 c1 with
  | case1 a hlen i hi c0 c1 h hi' x t u ih =>
    have hx : x.toNat = A.digit i.toNat := by
      simp only [x]; rw [BigNat.get_toNat]; exact hfr _ (Nat.le_refl _) hi'
    have hsucc := toNat_succ_of_lt h
    obtain ⟨t1, t2⟩ := toNat_mulAdd x ten38Lo c0 0
    obtain ⟨u1, u2⟩ := toNat_mulAdd x ten38Hi c1 t.2
    obtain ⟨r1, r2⟩ := ih (fun j h1 h2 => by
        rw [BigNat.digit_set, ite_eq_right (by lia)]; exact hfr j (by lia) h2) (by
      rw [hsucc, BigNat.valUpTo_set_succ, show A.valUpTo (i.toNat + 1) =
        A.valUpTo i.toNat + A.digit i.toNat * 2 ^ (64 * i.toNat) from rfl,
        show 64 * (i.toNat + 1) = 64 * i.toNat + 64 by lia, Nat.pow_add]
      have hT := ten38_toNat
      have hd1 := Nat.div_add_mod (x.toNat * ten38Lo.toNat + c0.toNat + (0 : UInt64).toNat) (2 ^ 64)
      have hd2 := Nat.div_add_mod (x.toNat * ten38Hi.toNat + c1.toNat + t.2.toNat) (2 ^ 64)
      rw [← t1, ← t2] at hd1
      rw [← u1, ← u2] at hd2
      rw [hx] at hd1 hd2
      simp only [UInt64.toNat_zero, Nat.add_zero] at hd1
      generalize (2 : Nat) ^ (64 * i.toNat) = X at *
      generalize (2 : Nat) ^ 64 = W at *
      generalize (10 : Nat) ^ 38 = T at *
      grind)
    refine ⟨r1, fun j hj => ?_⟩
    rw [r2 j hj, BigNat.digit_set, ite_eq_right (by lia)]
  | case2 a hlen i hi c0 c1 h =>
    have hle := not_lt_toNat h
    have hil : i.toNat = len.toNat := by lia
    have h1 : (len + 1).toNat = len.toNat + 1 :=
      toNat_succ_of_lt_size (by have := a.n_lt_size; lia)
    refine ⟨?_, fun j hj => ?_⟩
    · rw [show len.toNat + 2 = (len + 1).toNat + 1 by lia, BigNat.valUpTo_set_succ, h1,
        BigNat.valUpTo_set_succ, show 64 * (len.toNat + 1) = 64 * len.toNat + 64 by lia, Nat.pow_add]
      rw [hil] at hinv
      rw [← hinv]
      generalize (2 : Nat) ^ (64 * len.toNat) = X
      grind
    · rw [BigNat.digit_set, ite_eq_right (by lia), BigNat.digit_set, ite_eq_right (by lia)]

public theorem valUpTo_add_of_zero (a : BigNat) (k : Nat) (h : ∀ j, k ≤ j → a.digit j = 0) (d : Nat) :
    a.valUpTo (k + d) = a.valUpTo k := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, BigNat.valUpTo, ih, h _ (by lia)]
    simp

public theorem val_eq_valUpTo_of_zero (a : BigNat) (k : Nat) (h : ∀ j, k ≤ j → a.digit j = 0) :
    a.val = a.valUpTo k := by
  by_cases hk : a.n ≤ k
  · exact (BigNat.valUpTo_of_n_le a k hk).symm
  · rw [BigNat.val, show a.n = k + (a.n - k) by lia, valUpTo_add_of_zero a k h]

public theorem decRange_38 (b : ByteArray) (i : Nat) (hd : AllDigits b i 38) :
    (read19 b i * ten19 + read19 b (i + 19)).toNat +
        (UInt64.mulHi (read19 b i) ten19 +
          (if read19 b i * ten19 + read19 b (i + 19) < read19 b (i + 19) then 1 else 0)).toNat * 2 ^ 64 =
      decRange b i 38 := by
  have r1 := read19_spec b i (fun j hj => hd j (by lia))
  have r2 := read19_spec b (i + 19) (AllDigits.sub hd 19 19 (by lia))
  have l1 := decRange_lt b i 19
  rw [toNat_c0_c1 _ _ (by rw [r1]; exact l1), r1, r2,
    show 38 = 19 + 19 from rfl, decRange_add b i 19 19 (AllDigits.sub hd 19 19 (by lia))]

public theorem parseSteps_spec (b : ByteArray) (m : Nat) :
    ∀ (i : Nat) (a : BigNat) (len : USize) (h), AllDigits b i (38 * m) →
      (∀ j, len.toNat ≤ j → a.digit j = 0) →
      (parseSteps b m i a len h).val = a.val * 10 ^ (38 * m) + decRange b i (38 * m) := by
  induction m with
  | zero => intro i a len h _ _; simp [parseSteps, decRange]
  | succ m ih =>
    intro i a len h hd hz
    have h2 : (len + 2).toNat = len.toNat + 2 :=
      toNat_add_of_lt_size (by rw [two_usize_toNat]; have := a.n_lt_size; lia) |>.trans
        (by rw [two_usize_toNat])
    have hd38 := decRange_38 b i (fun j hj => hd j (by lia))
    obtain ⟨r1, r2⟩ := mulAdd38Loop_spec a (decRange b i 38) a len (by lia) 0 (by simp) _ _
      (fun _ _ _ => rfl) (by simp only [USize.toNat_zero, Nat.mul_zero, Nat.pow_zero, Nat.mul_one,
        BigNat.valUpTo, Nat.zero_mul, Nat.zero_add]; exact hd38)
    simp only [parseSteps]
    rw [ih (i + 38) _ (len + 2) _ (AllDigits.sub hd 38 (38 * m) (by lia)) (fun j hj => by
      rw [h2] at hj; rw [r2 j hj]; exact hz j (by lia))]
    rw [val_eq_valUpTo_of_zero _ (len + 2).toNat (fun j hj => by
      rw [h2] at hj; rw [r2 j hj]; exact hz j (by lia)), h2, r1,
      ← val_eq_valUpTo_of_zero a len.toNat hz,
      show 38 * (m + 1) = 38 + 38 * m by lia,
      decRange_add b i 38 (38 * m) (AllDigits.sub hd 38 (38 * m) (by lia)), Nat.pow_add]
    generalize (10 : Nat) ^ 38 = T
    generalize (10 : Nat) ^ (38 * m) = M
    grind

public theorem readHead_spec (b : ByteArray) (lo f : Nat) (hf : f < 38) (hd : AllDigits b lo f) :
    (readDigits b lo (f - 19) 0 * ten19 + readDigits b (lo + (f - 19)) (f - (f - 19)) 0).toNat +
        ((readDigits b lo (f - 19) 0).mulHi ten19 +
          (if readDigits b lo (f - 19) 0 * ten19 + readDigits b (lo + (f - 19)) (f - (f - 19)) 0 <
            readDigits b (lo + (f - 19)) (f - (f - 19)) 0 then 1 else 0)).toNat * 2 ^ 64 =
      decRange b lo f := by
  have hhi := readDigits_spec b (f - 19) lo 0 (fun j hj => hd j (by lia)) (by
    have := decRange_lt b lo (f - 19)
    have : (10 : Nat) ^ (f - 19) ≤ 10 ^ 18 := Nat.pow_le_pow_right (by decide) (by lia)
    have : (10 : Nat) ^ 18 < 2 ^ 64 := by decide +kernel
    simp; lia)
  have hlw := readDigits_spec b (f - (f - 19)) (lo + (f - 19)) 0
    (AllDigits.sub hd (f - 19) (f - (f - 19)) (by lia)) (by
    have := decRange_lt b (lo + (f - 19)) (f - (f - 19))
    have : (10 : Nat) ^ (f - (f - 19)) ≤ 10 ^ 19 := Nat.pow_le_pow_right (by decide) (by lia)
    have : (10 : Nat) ^ 19 < 2 ^ 64 := by decide +kernel
    simp; lia)
  simp only [UInt64.toNat_zero, Nat.zero_mul, Nat.zero_add] at hhi hlw
  have hhi19 : (readDigits b lo (f - 19) 0).toNat < 10 ^ 19 := by
    rw [hhi]
    exact Nat.lt_of_lt_of_le (decRange_lt b lo (f - 19)) (Nat.pow_le_pow_right (by decide) (by lia))
  rw [toNat_c0_c1 _ _ hhi19, hhi, hlw]
  have e := decRange_add b lo (f - 19) (f - (f - 19)) (AllDigits.sub hd (f - 19) (f - (f - 19)) (by lia))
  rw [show f - 19 + (f - (f - 19)) = f by lia] at e
  rw [e]
  by_cases h19 : 19 ≤ f
  · rw [show f - (f - 19) = 19 by lia]
  · rw [show f - 19 = 0 by lia]; simp [decRange]

public theorem ofDigitsFast_main (b : ByteArray) (lo len : Nat) (hd : AllDigits b lo len)
    (z : BigNat) (hzd : ∀ j, 2 ≤ j → z.digit j = 0)
    (hz2 : z.valUpTo 2 = decRange b lo (len % 38)) (h) :
    (parseSteps b (len / 38) (lo + len % 38) z 2 h).val = decRange b lo len := by
  have hlf : len = len % 38 + 38 * (len / 38) := by lia
  rw [parseSteps_spec b (len / 38) _ z 2 h (AllDigits.sub hd (len % 38) (38 * (len / 38)) (by lia))
    (by rw [two_usize_toNat]; exact hzd), val_eq_valUpTo_of_zero z 2 hzd, hz2]
  conv => rhs; rw [hlf]
  rw [decRange_add b lo (len % 38) (38 * (len / 38))
    (AllDigits.sub hd (len % 38) (38 * (len / 38)) (by lia))]

public theorem ofDigitsFast_spec (b : ByteArray) (lo len : Nat) (hlen : lo + len ≤ b.size)
    (hd : AllDigits b lo len) (hok : (ofDigitsFast b lo len).ok) :
    (ofDigitsFast b lo len).get.val = decRange b lo len ∧ (ofDigitsFast b lo len).get.IsNorm := by
  revert hok
  unfold ofDigitsFast
  dsimp only
  split
  · next h =>
    intro _
    simp only [Res.pure_get]
    refine ⟨?_, BigNat.isNorm_normalize _⟩
    rw [BigNat.val_normalize]
    have hc := readHead_spec b lo (len % 38) (Nat.mod_lt _ (by decide))
      (fun j hj => hd j (by have := Nat.mod_le len 38; lia))
    apply ofDigitsFast_main b lo len hd
    · intro j hj
      rw [BigNat.digit_set, ite_eq_right (by simp; lia), BigNat.digit_set,
        ite_eq_right (by simp; lia), BigNat.digit_zeros]
    · rw [← hc]
      simp only [BigNat.valUpTo, BigNat.digit_set, BigNat.digit_zeros]
      simp
  · intro hok
    exact ofDigits_spec b lo len hlen hok

public theorem ofDigitsFast_ok (b : ByteArray) (lo len : Nat)
    (hfit : (len + 2) * 8 ≤ maxBytes) : (ofDigitsFast b lo len).ok := by
  unfold ofDigitsFast
  dsimp only
  rw [dite_eq_left (by lia)]
  trivial


/-! ## Correctness of printing -/

/-- The last `k` decimal digits of `r`, zero-padded. -/
@[expose] public def padDigits : Nat → Nat → List Char
  | 0, _ => []
  | k + 1, r => padDigits k (r / 10) ++ [(r % 10).digitChar]

public theorem toDigits_mul_add (q : Nat) (hq : 0 < q) (k r : Nat) (hr : r < 10 ^ k) :
    Nat.toDigits 10 (q * 10 ^ k + r) = Nat.toDigits 10 q ++ padDigits k r := by
  induction k generalizing r with
  | zero => simp at hr; subst hr; simp [padDigits]
  | succ k ih =>
    have hge : 10 ≤ q * 10 ^ (k + 1) + r := by
      have : 10 ≤ 10 ^ (k + 1) := by
        rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
      have : 10 ^ (k + 1) ≤ q * 10 ^ (k + 1) := Nat.le_mul_of_pos_left _ hq
      lia
    rw [Nat.toDigits_eq_ite (by decide), ite_eq_right (by lia), padDigits]
    have hd : (q * 10 ^ (k + 1) + r) / 10 = q * 10 ^ k + r / 10 := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ (by decide),
        Nat.add_comm]
    have hm : (q * 10 ^ (k + 1) + r) % 10 = r % 10 := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.add_comm, Nat.add_mul_mod_self_right]
    rw [hd, hm, ih (r / 10) (by rw [Nat.pow_succ] at hr; lia), List.append_assoc]

public theorem padDigits_zero (k : Nat) : padDigits k 0 = List.replicate k '0' := by
  induction k with
  | zero => rfl
  | succ k ih => rw [padDigits, Nat.zero_div, ih, Nat.zero_mod, List.replicate_succ']; simp

public theorem padDigits_eq (k : Nat) (hk : 0 < k) (r : Nat) (hr : r < 10 ^ k) :
    padDigits k r = List.replicate (k - (Nat.toDigits 10 r).length) '0' ++ Nat.toDigits 10 r := by
  induction k generalizing r with
  | zero => lia
  | succ k ih =>
    rw [padDigits]
    by_cases h10 : 10 ≤ r
    · have hk' : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · subst h; simp at hr; lia
        · exact h
      rw [ih hk' (r / 10) (by rw [Nat.pow_succ] at hr; lia),
        Nat.toDigits_eq_ite (n := r) (by decide), ite_eq_right (by lia), List.length_append,
        List.length_singleton, List.append_assoc]
      congr 2
      lia
    · rw [show r / 10 = 0 by lia, padDigits_zero, Nat.toDigits_of_lt_base (by lia),
        show r % 10 = r by lia]
      simp

public theorem usize_eq_zero_iff (a : BigNat) (ha : a.IsNorm) : a.usize = 0 ↔ a.val = 0 := by
  constructor
  · intro h0
    have : a.n = 0 := by have := a.usize_toNat; rw [h0] at this; simpa using this.symm
    rw [BigNat.val, this]; rfl
  · intro hv
    have := a.n_le_of_val_lt ha 0 (by rw [hv]; decide)
    exact USize.toNat_inj.mp (by rw [a.usize_toNat]; simp; lia)

/-! ## Division by `10^19` -/


/-- The check in `div19`: `q * 10^19 + rem = r * 2^64 + x` with `rem < 10^19`. -/
public theorem div19_check (r x q : UInt64)
    (h : (UInt64.mulHi q ten19 + (if x < x - q * ten19 then 1 else 0) == r &&
      decide (x - q * ten19 < ten19)) = true) :
    q.toNat = (r.toNat * 2 ^ 64 + x.toNat) / 10 ^ 19 := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hp := UInt64.toNat_mulHi_mul_add q ten19
  have hq := q.toNat_lt
  have hx := x.toNat_lt
  have hm : (UInt64.mulHi q ten19).toNat < 10 ^ 19 := by
    rw [UInt64.toNat_mulHi, ten19_toNat, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64), Nat.mul_comm]
    exact Nat.mul_lt_mul_of_pos_left hq (by lia)
  have hmul : (q * ten19).toNat = q.toNat * 10 ^ 19 % 2 ^ 64 := by
    rw [UInt64.toNat_mul, ten19_toNat]
  rw [ten19_toNat] at hp
  have hrem : (x - q * ten19).toNat = (x.toNat + (2 ^ 64 - (q * ten19).toNat)) % 2 ^ 64 := by
    rw [UInt64.toNat_sub]; lia
  have hr2 : (x - q * ten19).toNat < 10 ^ 19 := by
    rw [UInt64.lt_iff_toNat_lt, ten19_toNat] at h2; exact h2
  rw [← h1, UInt64.toNat_add, toNat_ite_01]
  have hml := (q * ten19).toNat_lt
  by_cases hc : x < x - q * ten19
  · rw [ite_eq_left hc]
    rw [UInt64.lt_iff_toNat_lt] at hc
    have hb : (x - q * ten19).toNat = x.toNat + 2 ^ 64 - (q * ten19).toNat := by lia
    rw [Nat.mod_eq_of_lt (by lia)]
    apply Eq.symm
    apply Nat.div_eq_of_lt_le <;> lia
  · rw [ite_eq_right hc]
    rw [UInt64.lt_iff_toNat_lt] at hc
    have hb : (x - q * ten19).toNat = x.toNat - (q * ten19).toNat := by lia
    rw [Nat.mod_eq_of_lt (by rw [Nat.add_zero]; exact UInt64.toNat_lt _)]
    apply Eq.symm
    apply Nat.div_eq_of_lt_le <;> lia

public theorem div19_spec (r x : UInt64) (hr : r.toNat < 10 ^ 19) :
    (div19 r x).toNat = (r.toNat * 2 ^ 64 + x.toNat) / 10 ^ 19 := by
  unfold div19
  dsimp only
  generalize div19Est r x = q
  by_cases h : (UInt64.mulHi q ten19 + (if x < x - q * ten19 then 1 else 0) == r &&
      decide (x - q * ten19 < ten19)) = true
  · rw [ite_eq_left h]; exact div19_check r x q h
  · rw [ite_eq_right h, UInt64.toNat_divWide (by rw [ten19_toNat]; exact hr), ten19_toNat]

/-- The remainder that `div19Loop` carries. -/
public theorem div19_rem (r x : UInt64) (hr : r.toNat < 10 ^ 19) :
    (x - div19 r x * ten19).toNat = (r.toNat * 2 ^ 64 + x.toNat) % 10 ^ 19 := by
  have hq := div19_spec r x hr
  have hdm := Nat.div_add_mod (r.toNat * 2 ^ 64 + x.toNat) (10 ^ 19)
  have hml := Nat.mod_lt (r.toNat * 2 ^ 64 + x.toNat) (show 0 < 10 ^ 19 by decide)
  have hx := x.toNat_lt
  generalize hQ : (r.toNat * 2 ^ 64 + x.toNat) / 10 ^ 19 = Q at hq hdm
  generalize hR : (r.toNat * 2 ^ 64 + x.toNat) % 10 ^ 19 = R at hml hdm ⊢
  rw [UInt64.toNat_sub, UInt64.toNat_mul, hq, ten19_toNat]
  have hP : Q * 10 ^ 19 + R = r.toNat * 2 ^ 64 + x.toNat := by rw [Nat.mul_comm]; exact hdm
  obtain ⟨P, hPd⟩ : ∃ P, Q * 10 ^ 19 = P := ⟨_, rfl⟩
  rw [hPd] at hP ⊢
  have e64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  have e19 : (10 : Nat) ^ 19 = 10000000000000000000 := rfl
  rw [e64] at hP hx ⊢; rw [e19] at hml
  lia

/--
`div19Loop` divides `a[0, j)`, below the remainder `r`, by `10^19`: the quotient digits replace
`a[0, j)`, digits from `j` to `j0` (the quotient digits so far) and others except `sc` stay.
-/
public theorem div19Loop_spec (a : BigNat) (sc : USize) (hsc) (j : USize) (hj) (r : UInt64)
    (hr : r.toNat < 10 ^ 19) (j0 : Nat) (hj0 : j.toNat ≤ j0) (hj0' : j0 ≤ sc.toNat) :
    (div19Loop a sc hsc j hj r).valUpTo j0 + a.valUpTo j.toNat =
        (a.valUpTo j.toNat + 2 ^ (64 * j.toNat) * r.toNat) / 10 ^ 19 + a.valUpTo j0 ∧
      (div19Loop a sc hsc j hj r).digit sc.toNat =
        (a.valUpTo j.toNat + 2 ^ (64 * j.toNat) * r.toNat) % 10 ^ 19 ∧
      ∀ p, j0 ≤ p → p ≠ sc.toNat → (div19Loop a sc hsc j hj r).digit p = a.digit p := by
  fun_induction div19Loop a sc hsc j hj r with
  | case1 a hsc j hj r h hp x q ih =>
    have hx : x.toNat = a.digit (j.toNat - 1) := by simp only [x, BigNat.get_toNat, hp]
    have hq : q.toNat = (r.toNat * 2 ^ 64 + x.toNat) / 10 ^ 19 := div19_spec r x hr
    have hrm := div19_rem r x hr
    have hrl : (x - q * ten19).toNat < 10 ^ 19 := by rw [hrm]; exact Nat.mod_lt _ (by decide)
    obtain ⟨i1, i2, i3⟩ := ih hrl (by rw [hp]; lia)
    rw [hp] at i1 i2
    -- the set digit
    have hset := BigNat.valUpTo_set' a (j - 1) (by lia) q j0 (j.toNat - 1) hp (by lia)
    have hlow : (a.set (j - 1) (by lia) q).valUpTo (j.toNat - 1) = a.valUpTo (j.toNat - 1) :=
      BigNat.valUpTo_set_of_le _ _ _ _ _ (by lia)
    rw [hlow] at i1 i2
    have hvj : a.valUpTo j.toNat = a.valUpTo (j.toNat - 1) + a.digit (j.toNat - 1) * 2 ^ (64 * (j.toNat - 1)) := by
      conv => lhs; rw [show j.toNat = (j.toNat - 1) + 1 by lia]
      rfl
    have hX : 2 ^ (64 * j.toNat) = 2 ^ (64 * (j.toNat - 1)) * 2 ^ 64 := by
      rw [← Nat.pow_add]; congr 1; lia
    have hLt := a.valUpTo_lt (j.toNat - 1)
    rw [← hx] at hvj hset
    rw [hrm] at i1 i2
    -- `N = L + X * (r * 2^64 + x)` and `r * 2^64 + x = q * D + r'`
    have hdm := Nat.div_add_mod (r.toNat * 2 ^ 64 + x.toNat) (10 ^ 19)
    have hml := Nat.mod_lt (r.toNat * 2 ^ 64 + x.toNat) (show 0 < 10 ^ 19 by decide)
    rw [← hq] at hdm
    generalize (r.toNat * 2 ^ 64 + x.toNat) % 10 ^ 19 = R at hdm hml i1 i2
    generalize a.valUpTo (j.toNat - 1) = L at *
    generalize (2 : Nat) ^ (64 * (j.toNat - 1)) = X at *
    rw [hvj, hX]
    have key : L + x.toNat * X + X * 2 ^ 64 * r.toNat = (L + X * R) + 10 ^ 19 * (q.toNat * X) := by
      have := congrArg (X * ·) hdm
      grind
    rw [key, Nat.add_mul_div_left _ _ (by decide), Nat.add_mul_mod_self_left]
    refine ⟨by lia, i2, fun p hpj hne => ?_⟩
    rw [i3 p hpj hne, BigNat.digit_set, ite_eq_right (by rw [hp]; lia)]
  | case2 a hsc j hj r h =>
    have h0 : j.toNat = 0 := by lia
    rw [h0]
    simp only [BigNat.valUpTo, Nat.mul_zero, Nat.pow_zero, Nat.one_mul, Nat.zero_add]
    refine ⟨?_, ?_, ?_⟩
    · rw [BigNat.valUpTo_set_of_le _ _ _ _ _ hj0', Nat.div_eq_of_lt hr]; lia
    · rw [BigNat.digit_set, ite_eq_left rfl, Nat.mod_eq_of_lt hr]
    · intro p _ hp; rw [BigNat.digit_set, ite_eq_right hp]

/-! ## Digits in the buffer -/

/-- The decimal digit byte of `v` at place `m`. -/
@[expose] public def placeByte (v m : Nat) : UInt8 := (48 + v / 10 ^ m % 10).toUInt8

/-- The bytes `s[lo, hi)` are the last `hi - lo` decimal digits of `v`. -/
@[expose] public def DigitsAt {L : Nat} (s : DecBuf L) (lo hi v : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → s.bytes[i]! = placeByte v (hi - 1 - i)

public theorem getElem!_write {L : Nat} (s : DecBuf L) (i : USize) (h) (d : UInt64) (j : Nat) :
    (s.write i h d).bytes[j]! = if j = i.toNat then digitByte d else s.bytes[j]! := by
  by_cases hj : j < L
  · have hj1 : j < (s.write i h d).bytes.size := by rw [(s.write i h d).size_eq]; exact hj
    have hj2 : j < s.bytes.size := by rw [s.size_eq]; exact hj
    rw [getElem!_pos (s.write i h d).bytes j hj1, getElem!_pos s.bytes j hj2]
    have e := getElem_uset' s.bytes i (digitByte d) (by rw [s.size_eq]; exact h) j
      (by rw [size_uset', s.size_eq]; exact hj)
    refine (e.trans ?_ : _)
    by_cases e' : j = i.toNat
    · rw [ite_eq_left e'.symm, ite_eq_left e']
    · rw [ite_eq_right (Ne.symm e'), ite_eq_right e']
  · have hj1 : ¬ j < (s.write i h d).bytes.size := by rw [(s.write i h d).size_eq]; exact hj
    have hj2 : ¬ j < s.bytes.size := by rw [s.size_eq]; exact hj
    rw [getElem!_neg (s.write i h d).bytes j hj1, getElem!_neg s.bytes j hj2, ite_eq_right (by lia)]

public theorem digitByte_eq (d : UInt64) : digitByte d = placeByte d.toNat 0 := by
  apply UInt8.toNat_inj.mp
  rw [digitByte_toNat, placeByte, Nat.pow_zero, Nat.div_one, UInt8.toNat_ofNat']
  have := Nat.mod_lt d.toNat (show 0 < 10 by decide)
  lia

public theorem placeByte_div10 (d m : Nat) : placeByte (d / 10) m = placeByte d (m + 1) := by
  simp only [placeByte, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

/-- `writeDigits` writes the last `k` digits of `d` at `[pos - k, pos)` and nothing else. -/
public theorem getElem!_writeDigits {L : Nat} (s : DecBuf L) (pos : USize) (hpos) (k : Nat) (hk)
    (d : UInt64) (j : Nat) :
    (writeDigits s pos hpos k hk d).bytes[j]! =
      if pos.toNat - k ≤ j ∧ j < pos.toNat then placeByte d.toNat (pos.toNat - 1 - j)
      else s.bytes[j]! := by
  induction k generalizing s pos d with
  | zero => simp only [writeDigits]; rw [ite_eq_right (by lia)]
  | succ k ih =>
    simp only [writeDigits]
    have h1 : (pos - 1).toNat = pos.toNat - 1 := toNat_pred (by lia)
    rw [ih, getElem!_write, h1, digitByte_eq, UInt64.toNat_div]
    simp only [show (10 : UInt64).toNat = 10 from rfl, placeByte_div10]
    by_cases e1 : pos.toNat - 1 - k ≤ j ∧ j < pos.toNat - 1
    · rw [ite_eq_left e1, ite_eq_left (by lia)]; congr 1; lia
    · rw [ite_eq_right e1]
      by_cases e2 : j = pos.toNat - 1
      · rw [ite_eq_left e2, ite_eq_left (by lia)]; congr 1; lia
      · rw [ite_eq_right e2, ite_eq_right (by lia)]

public theorem DigitsAt.mono_zero {L : Nat} {s : DecBuf L} {lo hi : Nat} (h : DigitsAt s lo hi 0)
    (lo' : Nat) (hl : lo ≤ lo') : DigitsAt s lo' hi 0 := by
  intro i h1 h2
  simp [h i (by lia) h2, placeByte]

public theorem placeByte_zero (m : Nat) : placeByte 0 m = 48 := by simp [placeByte]

/-- Splicing the digits of a high part and a low part of `K` digits. -/
public theorem DigitsAt.concat {L : Nat} {s : DecBuf L} {lo mid hi u w : Nat}
    (hu : DigitsAt s lo mid u) (hw : DigitsAt s mid hi w) (hmid : mid ≤ hi) (hwl : w < 10 ^ (hi - mid)) :
    DigitsAt s lo hi (u * 10 ^ (hi - mid) + w) := by
  intro i h1 h2
  by_cases hi' : mid ≤ i
  · rw [hw i hi' h2, placeByte, placeByte]
    congr 2
    -- place `m = hi - 1 - i < hi - mid`
    have hm : hi - mid = (hi - 1 - i) + (hi - mid - (hi - 1 - i)) := by lia
    rw [hm, Nat.pow_add, Nat.mul_comm (10 ^ (hi - 1 - i)), ← Nat.mul_assoc, Nat.add_comm,
      Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 10)), Nat.add_mod]
    have hk : 0 < hi - mid - (hi - 1 - i) := by lia
    have : u * 10 ^ (hi - mid - (hi - 1 - i)) % 10 = 0 := by
      rw [show hi - mid - (hi - 1 - i) = (hi - mid - (hi - 1 - i) - 1) + 1 by lia, Nat.pow_succ,
        ← Nat.mul_assoc, Nat.mul_mod_left]
    rw [this, Nat.add_zero, Nat.mod_mod]
  · rw [hu i h1 (by lia), placeByte, placeByte]
    congr 2
    have hm : hi - 1 - i = (hi - mid) + (mid - 1 - i) := by lia
    rw [hm, Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.add_comm,
      Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 10)), Nat.div_eq_of_lt hwl, Nat.zero_add]

public theorem writeDigits_digitsAt {L : Nat} (s : DecBuf L) (pos : USize) (hpos) (k : Nat) (hk)
    (d : UInt64) : DigitsAt (writeDigits s pos hpos k hk d) (pos.toNat - k) pos.toNat d.toNat := by
  intro i h1 h2
  rw [getElem!_writeDigits, ite_eq_left ⟨h1, h2⟩]

public theorem writeDigits_frame {L : Nat} (s : DecBuf L) (pos : USize) (hpos) (k : Nat) (hk)
    (d : UInt64) (j : Nat) (hj : j < pos.toNat - k ∨ pos.toNat ≤ j) :
    (writeDigits s pos hpos k hk d).bytes[j]! = s.bytes[j]! := by
  rw [getElem!_writeDigits, ite_eq_right (by lia)]

public theorem DigitsAt.congr {L L' : Nat} {s : DecBuf L} {s' : DecBuf L'} {lo hi v : Nat}
    (h : DigitsAt s lo hi v) (he : ∀ j, lo ≤ j → j < hi → s'.bytes[j]! = s.bytes[j]!) :
    DigitsAt s' lo hi v := fun i h1 h2 => (he i h1 h2).trans (h i h1 h2)

public theorem get_toNat' (a : BigNat) (i : USize) (h) (k : Nat) (hk : i.toNat = k) :
    (a.get i h).toNat = a.digit k := by
  subst hk; exact BigNat.get_toNat a i h

public theorem two_pow_le_valUpTo (a : BigNat) (k : Nat) (hk : 0 < k) (h : a.digit (k - 1) ≠ 0) :
    2 ^ (64 * (k - 1)) ≤ a.valUpTo k := by
  have e : a.valUpTo k = a.valUpTo (k - 1) + a.digit (k - 1) * 2 ^ (64 * (k - 1)) := by
    conv => lhs; rw [show k = (k - 1) + 1 by lia]
    rfl
  rw [e]
  have : 1 ≤ a.digit (k - 1) := by lia
  have := Nat.mul_le_mul_right (2 ^ (64 * (k - 1))) this
  lia

public theorem valUpTo_pred_of_zero (a : BigNat) (k : Nat) (hk : 0 < k) (h : a.digit (k - 1) = 0) :
    a.valUpTo (k - 1) = a.valUpTo k := by
  conv => rhs; rw [show k = (k - 1) + 1 by lia]
  simp [BigNat.valUpTo, h]

/--
`toDecimalBase` writes the value of `a[0, len)` into `s[lo, pos)`, which holds zeros, where
`pos - lo` is a multiple of 19 and the value fits, and changes nothing else.
-/
public theorem toDecimalBase_spec {L : Nat} (a : BigNat) (sc : USize) (hsc) (len : USize) (hlen)
    (s : DecBuf L) (pos : USize) (hpos) (lo : Nat) (hlo : lo ≤ pos.toNat)
    (h19 : (pos.toNat - lo) % 19 = 0) (htop : len.toNat = 0 ∨ a.digit (len.toNat - 1) ≠ 0)
    (hz : DigitsAt s lo pos.toNat 0) (hv : a.valUpTo len.toNat < 10 ^ (pos.toNat - lo)) :
    DigitsAt (toDecimalBase a sc hsc len hlen s pos hpos) lo pos.toNat (a.valUpTo len.toNat) ∧
      ∀ j, (j < lo ∨ pos.toNat ≤ j) →
        (toDecimalBase a sc hsc len hlen s pos hpos).bytes[j]! = s.bytes[j]! := by
  fun_induction toDecimalBase a sc hsc len hlen s pos hpos generalizing lo with
  | case1 a hsc len hlen s pos hpos h hp a' hn len' hl h19' ih =>
    -- the value and its quotient
    have hpos0 : 0 < a.valUpTo len.toNat := by
      rcases htop with h0 | h0
      · lia
      · have := two_pow_le_valUpTo a len.toNat h.1 h0
        have := Nat.one_le_two_pow (n := 64 * (len.toNat - 1)); lia
    have hlo19 : lo + 19 ≤ pos.toNat := by
      have : 0 < pos.toNat - lo := by
        rcases Nat.eq_zero_or_pos (pos.toNat - lo) with e | e
        · rw [e] at hv; simp at hv; lia
        · exact e
      lia
    obtain ⟨d1, d2, d3⟩ := div19Loop_spec a sc hsc len hlen 0 (by decide) len.toNat (Nat.le_refl _) hlen
    simp only [UInt64.toNat_zero, Nat.mul_zero, Nat.add_zero] at d1 d2
    have hq : a'.valUpTo len.toNat = a.valUpTo len.toNat / 10 ^ 19 := by
      simp only [a']; lia
    have hlen' : a'.valUpTo len'.toNat = a'.valUpTo len.toNat := by
      simp only [len']
      split
      · next e =>
        rw [hp]; apply valUpTo_pred_of_zero _ _ h.1
        have := get_toNat' a' (len - 1) (by lia) _ hp
        rw [← this]; simp only [beq_iff_eq] at e; rw [e]; rfl
      · rfl
    have htop' : len'.toNat = 0 ∨ a'.digit (len'.toNat - 1) ≠ 0 := by
      simp only [len']
      split
      · next e =>
        rw [hp]
        have ht : a'.digit (len.toNat - 1) = 0 := by
          have := get_toNat' a' (len - 1) (by lia) _ hp
          rw [← this]; simp only [beq_iff_eq] at e; rw [e]; rfl
        by_cases h1 : len.toNat - 1 = 0
        · exact Or.inl h1
        · refine Or.inr fun h2 => ?_
          -- then the quotient would have fewer digits than it does
          have e1 := valUpTo_pred_of_zero a' (len.toNat - 1) (by lia) h2
          have e2 := valUpTo_pred_of_zero a' len.toNat h.1 ht
          have hlt := a'.valUpTo_lt (len.toNat - 1 - 1)
          rcases htop with h0 | h0
          · lia
          have hge := two_pow_le_valUpTo a len.toNat h.1 h0
          have hd : a.valUpTo len.toNat / 2 ^ 64 ≤ a.valUpTo len.toNat / 10 ^ 19 :=
            Nat.div_le_div_left (by decide) (by decide)
          have hp2 : 2 ^ (64 * (len.toNat - 1)) / 2 ^ 64 = 2 ^ (64 * (len.toNat - 1 - 1)) := by
            rw [show 64 * (len.toNat - 1) = 64 * (len.toNat - 1 - 1) + 64 by lia, Nat.pow_add,
              Nat.mul_div_cancel _ (Nat.two_pow_pos 64)]
          have := Nat.div_le_div_right (c := 2 ^ 64) hge
          rw [hp2] at this
          rw [e1, e2, hq] at hlt
          lia
      · next e =>
        refine Or.inr fun h2 => ?_
        have := get_toNat' a' (len - 1) (by lia) _ hp
        simp only [beq_iff_eq] at e
        apply e; apply UInt64.toNat_inj.mp; rw [this, h2]; rfl
    have hrem : (a'.get sc (by lia)).toNat = a.valUpTo len.toNat % 10 ^ 19 := by
      rw [BigNat.get_toNat]; exact d2
    -- the recursive call on the region below the new chunk
    have hlo' : lo ≤ (pos - (19 : Nat).toUSize).toNat := by rw [h19']; lia
    obtain ⟨r1, r2⟩ := ih lo hlo' (by rw [h19']; lia) htop'
      (by
        intro i h1 h2
        rw [h19'] at h2
        rw [writeDigits_frame _ _ _ _ _ _ _ (by lia), hz i h1 (by lia), placeByte_zero,
          placeByte_zero])
      (by
        rw [hlen', hq, h19']
        rw [show pos.toNat - lo = 19 + (pos.toNat - 19 - lo) by lia, Nat.pow_add] at hv
        exact Nat.div_lt_of_lt_mul hv)
    rw [hlen', hq, h19'] at r1
    rw [h19'] at r2
    refine ⟨?_, fun j hj => ?_⟩
    · have hc := DigitsAt.concat r1
        ((writeDigits_digitsAt s pos hpos 19 h.2 (a'.get sc (by lia))).congr
          (fun j h1 _ => r2 j (Or.inr (by lia))))
        (by lia) (by rw [hrem, show pos.toNat - (pos.toNat - 19) = 19 by lia]; exact Nat.mod_lt _ (by decide))
      rw [hrem, show pos.toNat - (pos.toNat - 19) = 19 by lia, Nat.div_add_mod'] at hc
      exact hc
    · rw [r2 j (by lia), writeDigits_frame _ _ _ _ _ _ _ (by lia)]
  | case2 a hsc len hlen s pos hpos h =>
    refine ⟨?_, fun j _ => rfl⟩
    by_cases h0 : len.toNat = 0
    · rw [h0]; exact hz
    · exfalso
      rcases htop with h1 | h1
      · exact h0 h1
      have hge := two_pow_le_valUpTo a len.toNat (by lia) h1
      have := Nat.one_le_two_pow (n := 64 * (len.toNat - 1))
      have hpl : 0 < pos.toNat - lo := by
        rcases Nat.eq_zero_or_pos (pos.toNat - lo) with e | e
        · rw [e] at hv; simp at hv; lia
        · exact e
      lia

public theorem toDecimalBase_spec' {L : Nat} (c : BigNat) (n : USize) (hsc) (hlen) (v : Nat)
    (hcv : c.valUpTo n.toNat = v) (htop : n.toNat = 0 ∨ c.digit (n.toNat - 1) ≠ 0)
    (s : DecBuf L) (pos : USize) (hpos) (lo : Nat) (hlo : lo ≤ pos.toNat)
    (h19 : (pos.toNat - lo) % 19 = 0) (hz : DigitsAt s lo pos.toNat 0) (hv : v < 10 ^ (pos.toNat - lo)) :
    DigitsAt (toDecimalBase c n hsc n hlen s pos hpos) lo pos.toNat v ∧
      ∀ j, (j < lo ∨ pos.toNat ≤ j) → (toDecimalBase c n hsc n hlen s pos hpos).bytes[j]! = s.bytes[j]! := by
  subst hcv
  exact toDecimalBase_spec c n hsc n hlen s pos hpos lo hlo h19 htop hz hv

/-! ## The leaves and the recursion -/

public theorem toDecimalLeaf_spec {L : Nat} (a : BigNat) (ha : a.IsNorm) (s : DecBuf L) (pos : USize)
    (hpos) (lo : Nat) (hlo : lo ≤ pos.toNat) (h19 : (pos.toNat - lo) % 19 = 0)
    (hz : DigitsAt s lo pos.toNat 0) (hv : a.val < 10 ^ (pos.toNat - lo))
    (hok : (toDecimalLeaf a s pos hpos).ok) :
    DigitsAt (toDecimalLeaf a s pos hpos).get lo pos.toNat a.val ∧
      ∀ j, (j < lo ∨ pos.toNat ≤ j) → (toDecimalLeaf a s pos hpos).get.bytes[j]! = s.bytes[j]! := by
  revert hok
  unfold toDecimalLeaf
  split
  · next hf =>
    simp only [Res.bind_get, Res.bind_ok, Res.pure_get, Res.pure_ok, true_and, BigNat.n_zeros,
      a.usize_succ_toNat, Nat.lt_add_one, ↓reduceDIte]
    intro _
    obtain ⟨c1, -, c3⟩ := copyLoop_spec a a.usize 0 0 a.usize_toNat
      (BigNat.zeros (a.usize + 1) (by rw [a.usize_succ_toNat]; exact hf))
      (by simp [a.usize_toNat, a.usize_succ_toNat]) (by simp)
      (fun p _ => BigNat.digit_zeros _ _ p) (by simp [BigNat.valUpTo])
    simp only [show (0 : USize).toNat = 0 from rfl, Nat.zero_add, Nat.mul_zero, Nat.pow_zero,
      Nat.mul_one, a.usize_toNat] at c1
    refine toDecimalBase_spec' _ a.usize _ _ a.val (by simp only [a.usize_toNat]; exact c1) ?_ s pos hpos
      lo hlo h19 hz hv
    simp only [a.usize_toNat]
    rcases Nat.eq_zero_or_pos a.n with h0 | h0
    · exact Or.inl h0
    · refine Or.inr fun hd => ?_
      have e := valUpTo_pred_of_zero _ a.n h0 hd
      have hl := e ▸ BigNat.valUpTo_lt _ (a.n - 1)
      have hge := BigNat.pow_le_val a ha h0
      lia
  · simp

public theorem toDecimalLeaf_ok {L : Nat} (a : BigNat) (s : DecBuf L) (pos : USize) (hpos)
    (hfit : (a.n + 1) * 8 ≤ maxBytes) : (toDecimalLeaf a s pos hpos).ok := by
  unfold toDecimalLeaf
  rw [dite_eq_left hfit]
  simp only [Res.bind_ok, Res.pure_ok, true_and]
  split <;> trivial

/-- `pows[j]` is `10^(19 * 2^j)`. -/
@[expose] public def PowsInv19 (pows : Array BigNat) : Prop :=
  ∀ j (h : j < pows.size), pows[j].val = 10 ^ (19 * 2 ^ j) ∧ pows[j].IsNorm

public theorem decimalPows_spec (n fuel : Nat) (acc : Array BigNat) (hne : 0 < acc.size)
    (hacc : PowsInv19 acc) (hok : (decimalPows n fuel acc).ok) :
    PowsInv19 (decimalPows n fuel acc).get := by
  induction fuel generalizing acc with
  | zero => exact hacc
  | succ fuel ih =>
    revert hok
    simp only [decimalPows]
    split
    · next h =>
      simp only [Res.bind_get, Res.bind_ok]
      intro ⟨hok1, hok2⟩
      refine ih _ (by simp) ?_ hok2
      have hb : acc.back! = acc[acc.size - 1] := by
        rw [Array.back!, getElem!_pos acc _ (by lia)]
      obtain ⟨hv, hn⟩ := hacc (acc.size - 1) (by lia)
      rw [← hb] at hv hn
      obtain ⟨mv, mn⟩ := mul_spec acc.back! acc.back! hn hn hok1
      intro j hj
      rw [Array.size_push] at hj
      rw [Array.getElem_push]
      split
      · exact hacc j (by assumption)
      · have : j = acc.size - 1 + 1 := by lia
        subst this
        refine ⟨?_, mn⟩
        rw [mv, hv, ← Nat.pow_add, Nat.pow_succ]
        congr 1
        lia
    · exact fun _ => hacc

public theorem decimalPows_ok (n fuel : Nat) (acc : Array BigNat) (hne : 0 < acc.size)
    (hacc : PowsInv19 acc) : (decimalPows n fuel acc).ok := by
  induction fuel generalizing acc with
  | zero => trivial
  | succ fuel ih =>
    simp only [decimalPows]
    split
    · next h =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [Res.bind_ok]
      have hb : acc.back! = acc[acc.size - 1] := by
        rw [Array.back!, getElem!_pos acc _ (by lia)]
      obtain ⟨hv, hn⟩ := hacc (acc.size - 1) (by lia)
      rw [← hb] at hv hn
      have hok1 := mul_ok acc.back! acc.back! hn hn (by lia)
      refine ⟨hok1, ih _ (by simp) ?_⟩
      obtain ⟨mv, mn⟩ := mul_spec acc.back! acc.back! hn hn hok1
      intro j hj
      rw [Array.size_push] at hj
      rw [Array.getElem_push]
      split
      · exact hacc j (by assumption)
      · have : j = acc.size - 1 + 1 := by lia
        subst this
        refine ⟨?_, mn⟩
        rw [mv, hv, ← Nat.pow_add, Nat.pow_succ]
        congr 1
        lia
    · trivial

public theorem pows19_init : PowsInv19 #[ofUInt64 ten19] := by
  intro j hj
  have : j = 0 := by simp at hj; lia
  subst this
  have := val_ofUInt64 ten19
  exact ⟨this.1, this.2⟩

public theorem toDecimalRec_spec {L : Nat} (pows : Array BigNat) (hp : PowsInv19 pows) (k : Nat) :
    ∀ (a : BigNat) (s : DecBuf L) (pos : USize) (hpos) (lo : Nat), a.IsNorm → lo ≤ pos.toNat →
      (pos.toNat - lo) % 19 = 0 → DigitsAt s lo pos.toNat 0 → a.val < 10 ^ (pos.toNat - lo) →
      (toDecimalRec pows k a s pos hpos).ok →
      DigitsAt (toDecimalRec pows k a s pos hpos).get lo pos.toNat a.val ∧
        ∀ j, (j < lo ∨ pos.toNat ≤ j) →
          (toDecimalRec pows k a s pos hpos).get.bytes[j]! = s.bytes[j]! := by
  induction k with
  | zero =>
    intro a s pos hpos lo ha hlo h19 hz hv hok
    exact toDecimalLeaf_spec a ha s pos hpos lo hlo h19 hz hv hok
  | succ k ih =>
    intro a s pos hpos lo ha hlo h19 hz hv
    simp only [toDecimalRec]
    split
    · next h =>
      obtain ⟨pv, pn⟩ := hp k h.1
      split
      · intro hok; exact ih a s pos hpos lo ha hlo h19 hz hv hok
      · split
        · next hk =>
          simp only [Res.bind_get, Res.bind_ok]
          intro ⟨hok1, hok2⟩
          obtain ⟨qv, rv, qn, rn⟩ := divMod_spec a pows[k] ha pn hok1
          rw [pv] at qv rv
          have hdm : a.val = (divMod a pows[k]).get.1.val * 10 ^ (19 * 2 ^ k) +
              (divMod a pows[k]).get.2.val := by
            rw [qv, rv]; exact (Nat.div_add_mod' _ _).symm
          have hr : (divMod a pows[k]).get.2.val < 10 ^ (19 * 2 ^ k) := by
            rw [rv]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
          generalize (divMod a pows[k]).get = p at hdm hr qn rn qv rv hok2 ⊢
          revert hok2
          split
          · next hq =>
            intro hok2
            have h0 : p.1.val = 0 := (usize_eq_zero_iff _ qn).mp (beq_iff_eq.mp hq)
            have hpa : p.2.val = a.val := by rw [hdm, h0]; simp
            obtain ⟨r1, r2⟩ := ih p.2 s pos hpos lo rn hlo h19 hz (by rw [hpa]; exact hv)
              (by simp at hok2; exact hok2)
            rw [hpa] at r1
            exact ⟨r1, r2⟩
          · next hq =>
            try simp only [Res.bind_get, Res.bind_ok]
            intro ⟨hok2, hok3⟩
            have h0 : p.1.val ≠ 0 := fun h' => hq (beq_iff_eq.mpr ((usize_eq_zero_iff _ qn).mpr h'))
            have h' := toNat_sub_levelDigits k pos hk
            have hk := (levelFits_iff k pos).mp hk
            obtain ⟨D, hD⟩ : ∃ D, 19 * 2 ^ k = D := ⟨_, rfl⟩
            have h'' : (pos - (levelDigits k).toUSize).toNat = pos.toNat - D := by rw [h', hD]
            rw [hD] at hdm hr qv
            have hD19 : D % 19 = 0 := by rw [← hD]; exact Nat.mul_mod_right 19 _
            have hDle : D ≤ pos.toNat := hD ▸ hk
            have hge : 10 ^ D ≤ a.val := by
              rw [hdm]
              have : 1 ≤ p.1.val := Nat.pos_of_ne_zero h0
              exact Nat.le_add_right_of_le (Nat.le_mul_of_pos_left _ this)
            have hlt : D < pos.toNat - lo := by
              refine Nat.lt_of_not_le fun hc => ?_
              have := Nat.pow_le_pow_right (show 0 < 10 by decide) hc
              lia
            have hPD : pos.toNat - (pos.toNat - D) = D := by lia
            obtain ⟨r1, r2⟩ := ih p.2 s pos hpos (pos.toNat - D) rn (by lia)
              (by rw [hPD]; exact hD19) (hz.mono_zero _ (by lia)) (by rw [hPD]; exact hr) hok2
            have hqlt : p.1.val < 10 ^ ((pos - (levelDigits k).toUSize).toNat - lo) := by
              rw [h'', qv]
              apply Nat.div_lt_of_lt_mul
              rw [← Nat.pow_add, show D + (pos.toNat - D - lo) = pos.toNat - lo by lia]
              exact hv
            have hz1 : DigitsAt (toDecimalRec pows k p.snd s pos hpos).get lo
                (pos - (levelDigits k).toUSize).toNat 0 := by
              rw [h'']
              intro i h1 h2
              rw [r2 i (Or.inl h2), hz i h1 (by lia)]
              simp [placeByte]
            have hl1 : lo ≤ (pos - (levelDigits k).toUSize).toNat := by rw [h'']; lia
            have hm1 : ((pos - (levelDigits k).toUSize).toNat - lo) % 19 = 0 := by rw [h'']; lia
            have ih' := fun h1 h2 h3 h4 => ih p.1 _ _ _ lo qn h1 h2 h3 h4 hok3
            obtain ⟨t1, t2⟩ := ih' hl1 hm1 hz1 hqlt
            rw [h''] at t1 t2
            refine ⟨?_, fun j hj => ?_⟩
            · have hc := DigitsAt.concat t1 (r1.congr fun j h1 _ => t2 j (Or.inr h1)) (by lia)
                (by rw [hPD]; exact hr)
              rw [hPD, ← hdm] at hc
              exact hc
            · rw [t2 j (by lia), r2 j (by lia)]
        · intro hok; exact toDecimalLeaf_spec a ha s pos hpos lo hlo h19 hz hv hok
    · intro hok; exact toDecimalLeaf_spec a ha s pos hpos lo hlo h19 hz hv hok

public theorem toDecimalRec_ok {L : Nat} (pows : Array BigNat) (hp : PowsInv19 pows) (k : Nat) :
    ∀ (a : BigNat) (s : DecBuf L) (pos : USize) (hpos), a.IsNorm → (2 * a.n + 8) * 8 ≤ maxBytes →
      (toDecimalRec pows k a s pos hpos).ok := by
  induction k with
  | zero => intro a s pos hpos _ hfit; exact toDecimalLeaf_ok a s pos hpos (by lia)
  | succ k ih =>
    intro a s pos hpos ha hfit
    simp only [toDecimalRec]
    split
    · next h =>
      obtain ⟨-, pn⟩ := hp k h.1
      split
      · exact ih a s pos hpos ha hfit
      · split
        · simp only [Res.bind_ok]
          have hok1 := divMod_ok a pows[k] ha pn hfit
          obtain ⟨qv, rv, qn, rn⟩ := divMod_spec a pows[k] ha pn hok1
          have sq := BigNat.n_le_of_val_le a _ qn (by rw [qv]; exact Nat.div_le_self _ _)
          have sr := BigNat.n_le_of_val_le a _ rn (by rw [rv]; exact Nat.mod_le _ _)
          refine ⟨hok1, ?_⟩
          generalize (divMod a pows[k]).get = p at sq sr qn rn ⊢
          refine ⟨ih _ _ _ _ rn (by lia), ?_⟩
          split
          · trivial
          · exact ih _ _ _ _ qn (by lia)
        · exact toDecimalLeaf_ok a s pos hpos (by lia)
    · exact toDecimalLeaf_ok a s pos hpos (by lia)

/-! ## The final string -/

public theorem toList_ofByteArray_ascii (b : ByteArray) (h)
    (hasc : ∀ x ∈ b.data.toList, x.toNat < 128) :
    (String.ofByteArray b h).toList = b.data.toList.map Char.ofUInt8 := by
  have : String.ofByteArray b h = String.ofList (b.data.toList.map Char.ofUInt8) := by
    rw [← String.toByteArray_inj, String.toByteArray_ofList]
    show b = _
    simp only [List.utf8Encode, flatMap_ofUInt8 _ hasc]
  rw [this, String.toList_ofList]

public theorem placeByte_toNat (v m : Nat) : (placeByte v m).toNat = 48 + v / 10 ^ m % 10 := by
  have := Nat.mod_lt (v / 10 ^ m) (show 0 < 10 by decide)
  simp only [placeByte, Nat.toUInt8, UInt8.toNat_ofNat']
  lia

public theorem ofUInt8_eq (x : UInt8) (c : Char) (h : c.val.toNat = x.toNat) : Char.ofUInt8 x = c :=
  Char.ext (UInt32.toNat_inj.mp (by simp [Char.ofUInt8, h]))

public theorem ofUInt8_placeByte (v m : Nat) :
    Char.ofUInt8 (placeByte v m) = (v / 10 ^ m % 10).digitChar := by
  have h : v / 10 ^ m % 10 < 10 := Nat.mod_lt _ (by decide)
  simp only [placeByte]
  generalize v / 10 ^ m % 10 = d at h ⊢
  exact match d, h with
  | 0, _ => by rw [show Nat.digitChar 0 = '0' by simp]; exact ofUInt8_eq _ _ rfl
  | 1, _ => by rw [show Nat.digitChar 1 = '1' by simp]; exact ofUInt8_eq _ _ rfl
  | 2, _ => by rw [show Nat.digitChar 2 = '2' by simp]; exact ofUInt8_eq _ _ rfl
  | 3, _ => by rw [show Nat.digitChar 3 = '3' by simp]; exact ofUInt8_eq _ _ rfl
  | 4, _ => by rw [show Nat.digitChar 4 = '4' by simp]; exact ofUInt8_eq _ _ rfl
  | 5, _ => by rw [show Nat.digitChar 5 = '5' by simp]; exact ofUInt8_eq _ _ rfl
  | 6, _ => by rw [show Nat.digitChar 6 = '6' by simp]; exact ofUInt8_eq _ _ rfl
  | 7, _ => by rw [show Nat.digitChar 7 = '7' by simp]; exact ofUInt8_eq _ _ rfl
  | 8, _ => by rw [show Nat.digitChar 8 = '8' by simp]; exact ofUInt8_eq _ _ rfl
  | 9, _ => by rw [show Nat.digitChar 9 = '9' by simp]; exact ofUInt8_eq _ _ rfl

public theorem length_padDigits (k r : Nat) : (padDigits k r).length = k := by
  induction k generalizing r <;> simp [padDigits, *]

public theorem getElem_padDigits (k r i : Nat) (hi : i < (padDigits k r).length) :
    (padDigits k r)[i] = (r / 10 ^ (k - 1 - i) % 10).digitChar := by
  induction k generalizing r i with
  | zero => simp [length_padDigits] at hi
  | succ k ih =>
    simp only [padDigits, List.getElem_append]
    split
    · next h =>
      rw [length_padDigits] at h
      rw [ih, Nat.div_div_eq_div_mul, ← Nat.pow_succ', show k + 1 - 1 - i = k - 1 - i + 1 by lia]
    · next h =>
      simp only [padDigits, List.length_append, length_padDigits, List.length_singleton] at hi h
      have : i = k := by lia
      subst this
      simp

public theorem firstNonzero_eq {L : Nat} (s : DecBuf L) (m : Nat) (hm : m < L)
    (hz : ∀ i, i < m → s.bytes[i]! = 48) (hnz : m + 1 < L → s.bytes[m]! ≠ 48) :
    ∀ i, i ≤ m → s.firstNonzero i = m := by
  intro i hi
  obtain ⟨d, hd⟩ : ∃ d, d = m - i := ⟨_, rfl⟩
  induction d generalizing i with
  | zero =>
    have : i = m := by lia
    subst this
    unfold DecBuf.firstNonzero
    split
    · next h =>
      have hb := hnz h
      rw [getElem!_pos s.bytes i (by rw [s.size_eq]; lia)] at hb
      simp [hb]
    · rfl
  | succ d ih =>
    unfold DecBuf.firstNonzero
    have hb := hz i (by lia)
    rw [getElem!_pos s.bytes i (by rw [s.size_eq]; lia)] at hb
    rw [dite_eq_left (by lia)]
    simp only [hb, beq_self_eq_true, ↓reduceIte]
    exact ih (i + 1) (by lia) (by lia)

public theorem DigitsAt.of_eq {L : Nat} {s : DecBuf L} {lo hi hi' v : Nat} (e : hi = hi')
    (h : DigitsAt s lo hi v) : DigitsAt s lo hi' v := e ▸ h

public theorem DecBuf.toString_digits {L : Nat} (s : DecBuf L) (v : Nat) (hv0 : 0 < v)
    (hvL : v < 10 ^ L) (hd : DigitsAt s 0 L v) :
    (s.toString (s.firstNonzero 0)).toList = Nat.toDigits 10 v := by
  have hL : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h; simp at hvL; lia
    · exact h
  obtain ⟨d, hdd⟩ : ∃ d, (Nat.toDigits 10 v).length = d := ⟨_, rfl⟩
  have hd1 : 0 < d := hdd ▸ Nat.length_toDigits_pos
  have hvd : v < 10 ^ d := (Nat.length_toDigits_le_iff (by decide) hd1).mp (by lia)
  have hdL : d ≤ L := hdd ▸ (Nat.length_toDigits_le_iff (by decide) hL).mpr hvL
  have hvd' : 10 ^ (d - 1) ≤ v := by
    rcases Nat.eq_or_lt_of_le hd1 with h | h
    · rw [← h]; simp; lia
    · refine Nat.le_of_not_lt fun hc => ?_
      have := (Nat.length_toDigits_le_iff (by decide) (by lia)).mpr hc
      lia
  have hfz : s.firstNonzero 0 = L - d := by
    apply firstNonzero_eq s (L - d) (by lia)
    · intro i hi
      rw [hd i (Nat.zero_le _) (by lia), placeByte]
      have : v / 10 ^ (L - 1 - i) = 0 :=
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hvd (Nat.pow_le_pow_right (by decide) (by lia)))
      rw [this]; rfl
    · intro _ h
      rw [hd _ (Nat.zero_le _) (by lia), show L - 1 - (L - d) = d - 1 by lia] at h
      have hq : v / 10 ^ (d - 1) < 10 := Nat.div_lt_of_lt_mul (by
        rw [← Nat.pow_succ, Nat.succ_eq_add_one, show d - 1 + 1 = d by lia]; exact hvd)
      have hq1 : 1 ≤ v / 10 ^ (d - 1) :=
        (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr (by lia)
      have := congrArg UInt8.toNat h
      rw [placeByte_toNat] at this
      have : v / 10 ^ (d - 1) % 10 = v / 10 ^ (d - 1) := Nat.mod_eq_of_lt hq
      simp at *
      lia
    · exact Nat.zero_le _
  have hp : padDigits d v = Nat.toDigits 10 v := by
    rw [padDigits_eq d hd1 v hvd, hdd]; simp
  rw [hfz, ← hp]
  unfold DecBuf.toString
  rw [toList_ofByteArray_ascii]
  · apply List.ext_getElem
    · simp [ByteArray.data_extract, s.size_eq, length_padDigits]; lia
    · intro i h1 h2
      have hid : i < d := by rw [length_padDigits] at h2; exact h2
      simp only [List.getElem_map, ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
        List.getElem_take, List.getElem_drop, Array.getElem_toList]
      rw [getElem_padDigits]
      have := hd (L - d + i) (Nat.zero_le _) (by simp [ByteArray.data_extract, s.size_eq] at h1; lia)
      rw [getElem!_pos s.bytes _ (by simp [ByteArray.data_extract, s.size_eq] at h1; rw [s.size_eq]; lia)] at this
      rw [← ByteArray.getElem_eq_getElem_data, this, ofUInt8_placeByte,
        show L - 1 - (L - d + i) = d - 1 - i by lia]
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi' : i < d := by simp [ByteArray.data_extract, s.size_eq] at hi; lia
    have := s.ascii (L - d + i) (by rw [s.size_eq]; lia)
    simp only [Array.getElem_toList, ← ByteArray.getElem_eq_getElem_data, ByteArray.getElem_extract]
    exact this

public theorem val_lt_ten_pow (a : BigNat) : a.val < 10 ^ (19 * (a.n + a.n / 63 + 1)) := by
  have h1 := a.val_lt
  have h2 : 2 ^ (64 * a.n) ≤ 2 ^ (63 * (a.n + a.n / 63 + 1)) := Nat.pow_le_pow_right (by decide) (by lia)
  have h3 : 2 ^ (63 * (a.n + a.n / 63 + 1)) ≤ 10 ^ (19 * (a.n + a.n / 63 + 1)) := by
    rw [Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  lia

public theorem zeros_digitsAt (L : Nat) : DigitsAt (DecBuf.zeros L) 0 L 0 := by
  intro i _ h2
  rw [placeByte_zero, getElem!_pos (DecBuf.zeros L).bytes i (by rw [(DecBuf.zeros L).size_eq]; exact h2)]
  exact getElem_replicate' ..

/-- `toDecimal` computes the decimal digits of `a` unless it runs out of memory. -/
public theorem toDecimal_spec (a : BigNat) (ha : a.IsNorm) (hok : (toDecimal a).ok) :
    (toDecimal a).get.toList = Nat.toDigits 10 a.val := by
  revert hok
  unfold toDecimal
  split
  · next h0 =>
    intro _
    have : a.val = 0 := (usize_eq_zero_iff a ha).mp (beq_iff_eq.mp h0)
    rw [this, Nat.toDigits_zero]
    rfl
  · next h0 =>
    have hv0 : 0 < a.val := by
      have : a.val ≠ 0 := fun h => h0 (beq_iff_eq.mpr ((usize_eq_zero_iff a ha).mpr h))
      lia
    have hL : 19 * (a.n + a.n / 63 + 1) < USize.size := by
      have := a.n_le; have := maxBytes_lt; have := eight_le_maxBytes
      lia
    have e := natToUSize_toNat_of_lt _ hL
    dsimp only
    split
    · simp only [Res.bind_get, Res.bind_ok, Res.pure_get, Res.pure_ok, and_true]
      intro hok1
      apply DecBuf.toString_digits _ _ hv0 (val_lt_ten_pow a)
      have := (toDecimalLeaf_spec a ha _ _ _ 0 (Nat.zero_le _) (by rw [e]; lia)
        ((zeros_digitsAt _).of_eq e.symm) (by rw [e]; exact val_lt_ten_pow a) hok1).1
      exact this.of_eq e
    · simp only [Res.bind_get, Res.bind_ok, Res.pure_get, Res.pure_ok, and_true]
      intro ⟨hok1, hok2⟩
      apply DecBuf.toString_digits _ _ hv0 (val_lt_ten_pow a)
      have hp := decimalPows_spec a.n 64 _ (by simp) pows19_init hok1
      have := (toDecimalRec_spec _ hp _ a _ _ _ 0 ha (Nat.zero_le _) (by rw [e]; lia)
        ((zeros_digitsAt _).of_eq e.symm) (by rw [e]; exact val_lt_ten_pow a) hok2).1
      exact this.of_eq e

/-- `toDecimal` does not run out of memory if twice `a` fits into `maxBytes`. -/
public theorem toDecimal_ok (a : BigNat) (ha : a.IsNorm) (hfit : (2 * a.n + 8) * 8 ≤ maxBytes) :
    (toDecimal a).ok := by
  unfold toDecimal
  split
  · trivial
  · dsimp only
    split
    · simp only [Res.bind_ok, Res.pure_ok, and_true]
      exact toDecimalLeaf_ok _ _ _ _ (by lia)
    · simp only [Res.bind_ok, Res.pure_ok, and_true]
      have hok1 := decimalPows_ok a.n 64 _ (by simp) pows19_init
      have hp := decimalPows_spec a.n 64 _ (by simp) pows19_init hok1
      exact ⟨hok1, toDecimalRec_ok _ hp _ a _ _ _ ha hfit⟩


/-- Each entry of `pows` is a normalized power of five, with its exponent. -/
@[expose] public def PowsInv (pows : Array (BigNat × Nat)) : Prop :=
  ∀ j (h : j < pows.size), pows[j].1.val = 5 ^ pows[j].2 ∧ pows[j].1.IsNorm

public theorem PowsInv.push {ps : Array (BigNat × Nat)} (h : PowsInv ps) (x : BigNat × Nat)
    (hx : x.1.val = 5 ^ x.2 ∧ x.1.IsNorm) : PowsInv (ps.push x) := by
  intro j hj
  rw [Array.size_push] at hj
  rw [Array.getElem_push]
  split
  · exact h j _
  · exact hx

public theorem PowsInv.back {ps : Array (BigNat × Nat)} (h : PowsInv ps) {p : BigNat} {k : Nat}
    (he : ps.back? = some (p, k)) : p.val = 5 ^ k ∧ p.IsNorm := by
  rw [Array.back?_eq_getElem?, Array.getElem?_eq_some_iff] at he
  obtain ⟨hl, he⟩ := he
  have := h _ hl
  rw [he] at this
  exact this

public theorem pow5Word_toNat (k : Nat) (hk : k ≤ 27) : (pow5Word k).toNat = 5 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : 5 ^ (k + 1) ≤ 5 ^ 27 := Nat.pow_le_pow_right (by decide) hk
    have h2 : (5 : Nat) ^ 27 < 2 ^ 64 := by decide
    have h5 : (5 : UInt64).toNat = 5 := rfl
    rw [Nat.pow_succ] at h1
    rw [pow5Word, UInt64.toNat_mul, ih (by lia), h5, Nat.mod_eq_of_lt (by lia), Nat.mul_comm,
      ← Nat.pow_succ]

/-- The product of normalized numbers has at most the sum of their digit counts. -/
public theorem n_mul_le (a b : BigNat) (ha : a.IsNorm) (hb : b.IsNorm) (hok : (mul a b).ok) :
    (mul a b).get.n ≤ a.n + b.n := by
  obtain ⟨v, nm⟩ := mul_spec a b ha hb hok
  refine (mul a b).get.n_le_of_val_lt nm _ ?_
  rw [v, Nat.mul_add, Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le a.val_lt (Nat.le_of_lt b.val_lt) (Nat.two_pow_pos _)

public theorem parsePows_spec (fuel e : Nat) (hok : (parsePows fuel e).ok) :
    PowsInv (parsePows fuel e).get := by
  induction fuel generalizing e with
  | zero => intro j hj; simp [parsePows] at hj
  | succ fuel ih =>
    revert hok
    simp only [parsePows]
    split
    · next he =>
      intro _ j hj
      simp only [Res.pure_get, List.size_toArray, List.length_cons, List.length_nil] at hj ⊢
      obtain rfl : j = 0 := by lia
      obtain ⟨v, n⟩ := val_ofUInt64 (pow5Word e)
      exact ⟨by simpa [v] using pow5Word_toNat e he, by simpa using n⟩
    · simp only [Res.bind_get, Res.bind_ok]
      intro ⟨hok1, hok2⟩
      have hp := ih (e / 2) hok1
      revert hok2
      split
      · intro _; simp only [Res.pure_get]; exact hp
      · next p k hb =>
        obtain ⟨pv, pn⟩ := hp.back hb
        split
        · simp only [Res.bind_get, Res.bind_ok]
          intro ⟨hok3, hok4⟩
          obtain ⟨sv, sn⟩ := mul_spec p p pn pn hok3
          revert hok4
          split
          · simp only [Res.bind_get, Res.bind_ok, Res.pure_get]
            intro ⟨hok5, _⟩
            obtain ⟨mv, mn⟩ := val_mulAddSmall _ 5 0 hok5
            refine hp.push _ ⟨?_, mn⟩
            rw [mv, sv, pv, ← Nat.pow_add]
            show 5 ^ (k + k) * 5 + 0 = 5 ^ (2 * k + 1)
            rw [Nat.pow_succ, Nat.add_zero, Nat.two_mul]
          · intro _
            simp only [Res.pure_get]
            refine hp.push _ ⟨?_, sn⟩
            rw [sv, pv, ← Nat.pow_add, Nat.two_mul]
        · intro _; simp only [Res.pure_get]; exact hp

public theorem parsePows_ok (fuel e : Nat) : (parsePows fuel e).ok := by
  induction fuel generalizing e with
  | zero => trivial
  | succ fuel ih =>
    simp only [parsePows]
    split
    · trivial
    · simp only [Res.bind_ok]
      refine ⟨ih (e / 2), ?_⟩
      have hp := parsePows_spec fuel (e / 2) (ih (e / 2))
      split
      · trivial
      · next p k hb =>
        obtain ⟨-, pn⟩ := hp.back hb
        split
        · next hs =>
          simp only [Res.bind_ok]
          have hok3 := mul_ok p p pn pn (by lia)
          have hm := n_mul_le p p pn pn hok3
          refine ⟨hok3, ?_⟩
          split
          · simp only [Res.bind_ok]
            exact ⟨mulAddSmall_ok _ _ _ (by lia), trivial⟩
          · trivial
        · trivial

public theorem toUSize_toNat_of_lt_maxBytes (e : Nat) (he : e < maxBytes) : e.toUSize.toNat = e :=
  natToUSize_toNat_of_lt e (by have := maxBytes_lt; lia)

/-- The digits of `a * 2^e` for `e < maxBytes`. -/
public theorem n_shiftLeft_toUSize_le (a : BigNat) (e : Nat) (he : e < maxBytes)
    (hok : (shiftLeft a e.toUSize).ok) : (shiftLeft a e.toUSize).get.n ≤ a.n + e / 64 + 1 := by
  obtain ⟨v, nm⟩ := val_shiftLeft a e.toUSize hok
  refine (shiftLeft a e.toUSize).get.n_le_of_val_lt nm _ ?_
  rw [v, toUSize_toNat_of_lt_maxBytes e he]
  have h1 : 2 ^ e ≤ 2 ^ (64 * (e / 64 + 1)) := Nat.pow_le_pow_right (by decide) (by lia)
  calc a.val * 2 ^ e < 2 ^ (64 * a.n) * 2 ^ e :=
        Nat.mul_lt_mul_of_pos_right a.val_lt (Nat.two_pow_pos _)
    _ ≤ 2 ^ (64 * a.n) * 2 ^ (64 * (e / 64 + 1)) := Nat.mul_le_mul_left _ h1
    _ = 2 ^ (64 * (a.n + e / 64 + 1)) := by rw [← Nat.pow_add]; congr 1; lia

public theorem ofDigitsRec_spec (pows : Array (BigNat × Nat)) (hp : PowsInv pows) (b : ByteArray)
    (i : Nat) :
    ∀ lo len, lo + len ≤ b.size → AllDigits b lo len → (ofDigitsRec pows b i lo len).ok →
    (ofDigitsRec pows b i lo len).get.val = decRange b lo len ∧
      (ofDigitsRec pows b i lo len).get.IsNorm := by
  induction i with
  | zero => intro lo len hlen hd hok; exact ofDigitsFast_spec b lo len hlen hd hok
  | succ i ih =>
    intro lo len hlen hd
    simp only [ofDigitsRec]
    split
    · next h =>
      obtain ⟨pv, pn⟩ := hp i h.1
      generalize pows[i] = q at pv pn ⊢
      obtain ⟨p, e⟩ := q
      dsimp only at pv pn ⊢
      split
      · next hl =>
        simp only [Res.bind_get, Res.bind_ok]
        intro ⟨hok1, hok2, hok3⟩
        obtain ⟨hv, hn⟩ := ih lo (len - e) (by lia) (fun k hk => hd k (by lia)) hok1
        obtain ⟨lv, ln⟩ := ih (lo + (len - e)) e (by lia)
          (fun k hk => by rw [Nat.add_assoc]; exact hd _ (by lia)) hok2
        generalize (ofDigitsRec pows b i lo (len - e)).get = x at hv hn hok3 ⊢
        generalize (ofDigitsRec pows b i (lo + (len - e)) e).get = y at lv ln hok3 ⊢
        revert hok3
        split
        · next hs =>
          simp only [Res.bind_get, Res.bind_ok]
          intro ⟨hok4, hok5, hok6⟩
          obtain ⟨mv, mn⟩ := mul_spec x p hn pn hok4
          obtain ⟨sv, sn⟩ := val_shiftLeft _ _ hok5
          obtain ⟨av, an⟩ := add_spec _ y hok6
          refine ⟨?_, an⟩
          rw [av, sv, mv, hv, lv, pv, toUSize_toNat_of_lt_maxBytes e hs.1, Nat.mul_assoc,
            ← Nat.mul_pow]
          conv => rhs; rw [show len = (len - e) + e by lia]
          rw [decRange_add b lo _ _ (fun k hk => by rw [Nat.add_assoc]; exact hd _ (by lia))]
        · exact ofDigits_spec b lo len hlen
      · exact ih lo len hlen hd
    · exact ofDigitsFast_spec b lo len hlen hd

/-- `ofDigitsRec` does not run out of memory if twice `len` fits into `maxBytes`. -/
public theorem ofDigitsRec_ok (pows : Array (BigNat × Nat)) (hp : PowsInv pows) (b : ByteArray)
    (i : Nat) :
    ∀ lo len, lo + len ≤ b.size → AllDigits b lo len → (len + 2) * 8 ≤ maxBytes →
    (ofDigitsRec pows b i lo len).ok := by
  induction i with
  | zero => intro lo len _ _ hfit; exact ofDigitsFast_ok b lo len hfit
  | succ i ih =>
    intro lo len hlen hd hfit
    simp only [ofDigitsRec]
    split
    · next h =>
      obtain ⟨-, pn⟩ := hp i h.1
      generalize pows[i] = q at pn ⊢
      obtain ⟨p, e⟩ := q
      dsimp only at pn ⊢
      split
      · next hl =>
        simp only [Res.bind_ok]
        have hd1 : AllDigits b lo (len - e) := fun k hk => hd k (by lia)
        have hd2 : AllDigits b (lo + (len - e)) e :=
          fun k hk => by rw [Nat.add_assoc]; exact hd _ (by lia)
        have hok1 := ih lo (len - e) (by lia) hd1 (by lia)
        have hok2 := ih (lo + (len - e)) e (by lia) hd2 (by lia)
        obtain ⟨-, hn⟩ := ofDigitsRec_spec pows hp b i lo _ (by lia) hd1 hok1
        obtain ⟨-, ln⟩ := ofDigitsRec_spec pows hp b i _ _ (by lia) hd2 hok2
        refine ⟨hok1, hok2, ?_⟩
        generalize (ofDigitsRec pows b i lo (len - e)).get = x at hn ⊢
        generalize (ofDigitsRec pows b i (lo + (len - e)) e).get = y at ln ⊢
        split
        · next hs =>
          simp only [Res.bind_ok]
          have hok4 := mul_ok x p hn pn (by lia)
          have hm := n_mul_le x p hn pn hok4
          have hok5 := shiftLeft_ok (mul x p).get e.toUSize
            (by rw [toUSize_toNat_of_lt_maxBytes e hs.1]; lia)
          have hs' := n_shiftLeft_toUSize_le (mul x p).get e hs.1 hok5
          refine ⟨hok4, hok5, add_ok _ _ ?_⟩
          rcases Nat.le_total (shiftLeft (mul x p).get e.toUSize).get.n y.n with h' | h'
          · rw [Nat.max_eq_right h']; lia
          · rw [Nat.max_eq_left h']; lia
        · exact ofDigits_ok b lo len hlen hfit
      · exact ih lo len hlen hd hfit
    · exact ofDigitsFast_ok b lo len hfit

/--
`ofDigitsDC` computes the value of the decimal digits `b[lo, lo + len)` unless it runs out of
memory.
-/
public theorem ofDigitsDC_spec (b : ByteArray) (lo len : Nat) (hlen : lo + len ≤ b.size)
    (hd : AllDigits b lo len) (hok : (ofDigitsDC b lo len).ok) :
    (ofDigitsDC b lo len).get.val = decRange b lo len ∧ (ofDigitsDC b lo len).get.IsNorm := by
  revert hok
  unfold ofDigitsDC
  split
  · exact ofDigitsFast_spec b lo len hlen hd
  · simp only [Res.bind_get, Res.bind_ok]
    intro ⟨hok1, hok2⟩
    have hp := parsePows_spec 64 (len / 2) hok1
    exact ofDigitsRec_spec _ hp b _ lo len hlen hd hok2

/-- `ofDigitsDC` does not run out of memory if twice `len` fits into `maxBytes`. -/
public theorem ofDigitsDC_ok (b : ByteArray) (lo len : Nat) (hlen : lo + len ≤ b.size)
    (hd : AllDigits b lo len) (hfit : (len + 2) * 8 ≤ maxBytes) : (ofDigitsDC b lo len).ok := by
  unfold ofDigitsDC
  split
  · exact ofDigitsFast_ok b lo len hfit
  · simp only [Res.bind_ok]
    have hok1 := parsePows_ok 64 (len / 2)
    have hp := parsePows_spec 64 (len / 2) hok1
    exact ⟨hok1, ofDigitsRec_ok _ hp b _ lo len hlen hd hfit⟩

end Lean.Runtime.Big
