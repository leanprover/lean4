module

import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Wide
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
public import Verif.Init.Data.Nat.Big.Basic

/-! Digit slices, shifts by whole digits and bounds on products. -/

namespace ByteArray

public theorem getElem!_extract' (b : ByteArray) (s e i : Nat) :
    (b.extract s e)[i]! = if i < min e b.size - s then b[s + i]! else 0 := by
  by_cases h : i < min e b.size - s
  · rw [ite_eq_left h, getElem!_pos (b.extract s e) i (by rw [size_extract]; exact h),
      getElem!_pos b (s + i) (by lia), getElem_extract]
  · rw [ite_eq_right h, getElem!_neg (b.extract s e) i (by rw [size_extract]; exact h)]; rfl

public theorem getElem!_append' (a b : ByteArray) (i : Nat) :
    (a ++ b)[i]! = if i < a.size then a[i]! else b[i - a.size]! := by
  by_cases h : i < a.size
  · rw [ite_eq_left h, getElem!_pos (a ++ b) i (by rw [size_append]; lia), getElem!_pos a i h,
      getElem_append_left h]
  · rw [ite_eq_right h]
    by_cases h' : i < (a ++ b).size
    · rw [getElem!_pos (a ++ b) i h', getElem!_pos b (i - a.size) (by rw [size_append] at h'; lia),
        getElem_append_right (by lia)]
    · rw [getElem!_neg (a ++ b) i h', getElem!_neg b (i - a.size) (by rw [size_append] at h'; lia)]

public theorem getElem!_copySlice (src : ByteArray) (so : Nat) (dst : ByteArray) (dO len : Nat)
    (h1 : so + len ≤ src.size) (h2 : dO + len ≤ dst.size) (i : Nat) :
    (src.copySlice so dst dO len)[i]! =
      if dO ≤ i ∧ i < dO + len then src[so + (i - dO)]! else dst[i]! := by
  rw [copySlice_eq_append, getElem!_append', getElem!_append', getElem!_extract', getElem!_extract',
    getElem!_extract']
  simp only [size_data, size_append, size_extract]
  have e1 : min dO dst.size = dO := by lia
  have e2 : min (so + len) src.size = so + len := by lia
  have e3 : min len (src.size - so) = len := by lia
  simp only [e1, e2, e3, Nat.sub_zero, Nat.min_self, Nat.zero_add, Nat.add_sub_cancel_left]
  by_cases hA : i < dO
  · rw [ite_eq_left (show i < dO + len by lia), ite_eq_left hA, ite_eq_right (show ¬(dO ≤ i ∧ i < dO + len) by lia)]
    rw [ite_eq_left hA]
  · by_cases hB : i < dO + len
    · rw [ite_eq_left hB, ite_eq_right hA, ite_eq_left (show i - dO < len by lia), ite_eq_left ⟨by lia, hB⟩]
    · rw [ite_eq_right hB, ite_eq_right (show ¬(dO ≤ i ∧ i < dO + len) by lia)]
      by_cases hC : i - (dO + len) < dst.size - (dO + len)
      · rw [ite_eq_left hC, show dO + len + (i - (dO + len)) = i by lia]
      · rw [ite_eq_right hC, getElem!_neg dst i (by lia)]; rfl

end ByteArray

namespace Lean.Runtime.Big

public theorem BigNat.digit_extractDigits (a : BigNat) (lo hi h1 h2) (p : Nat) :
    (extractDigits a lo hi h1 h2).digit p =
      if p < hi.toNat - lo.toNat then a.digit (lo.toNat + p) else 0 := by
  have := maxBytes_lt; have := a.n_le; have := a.n_mul_eight_le
  have hs : min (hi.toNat * 8) a.bytes.size - lo.toNat * 8 = (hi.toNat - lo.toNat) * 8 := by lia
  have hn := n_extractDigits a lo hi h1 h2
  by_cases hp : p < hi.toNat - lo.toNat
  · have ha : lo.toNat + p < a.n := by lia
    simp only [BigNat.digit, hn, hp, ha, ↓reduceIte]
    simp only [extractDigits, ByteArray.readU64, ByteArray.getElem!_extract',
      shiftLeft_toNat lo (by lia), shiftLeft_toNat hi (by lia), hs]
    have e0 : lo.toNat * 8 + p * 8 = (lo.toNat + p) * 8 := by lia
    have e : ∀ m, lo.toNat * 8 + (p * 8 + m) = (lo.toNat + p) * 8 + m := fun m => by lia
    simp (disch := lia) only [ite_eq_left, e0, e]
  · simp only [BigNat.digit, hn, hp, ↓reduceIte]

public theorem BigNat.valUpTo_extractDigits (a : BigNat) (lo hi h1 h2) (k : Nat) (hk : k ≤ hi.toNat - lo.toNat) :
    (extractDigits a lo hi h1 h2).valUpTo k = a.valFrom lo.toNat k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [BigNat.valUpTo, ih (by lia), BigNat.digit_extractDigits, ite_eq_left (by lia), BigNat.valFrom]

public theorem BigNat.val_extractDigits (a : BigNat) (lo hi h1 h2) :
    (extractDigits a lo hi h1 h2).val = a.valFrom lo.toNat (hi.toNat - lo.toNat) := by
  rw [BigNat.val, n_extractDigits, BigNat.valUpTo_extractDigits _ _ _ _ _ _ (Nat.le_refl _)]

public theorem BigNat.n_le_of_val_lt (x : BigNat) (hx : x.IsNorm) (k : Nat) (h : x.val < 2 ^ (64 * k)) :
    x.n ≤ k := by
  rcases Nat.eq_zero_or_pos x.n with h0 | h0
  · lia
  · have := x.pow_le_val hx h0
    have : 2 ^ (64 * (x.n - 1)) < 2 ^ (64 * k) := Nat.lt_of_le_of_lt this h
    have := (Nat.pow_lt_pow_iff_right (by lia)).mp this
    lia

public theorem BigNat.valFrom_zero (a : BigNat) (k : Nat) : a.valFrom 0 k = a.valUpTo k := by
  have := a.valUpTo_add 0 k
  simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.one_mul] at this
  rw [this, show a.valUpTo 0 = 0 from rfl, Nat.zero_add]

public theorem BigNat.val_eq_valUpTo_add_valFrom (a : BigNat) (m : Nat) (hm : m ≤ a.n) :
    a.val = a.valUpTo m + 2 ^ (64 * m) * a.valFrom m (a.n - m) := by
  rw [BigNat.val, ← BigNat.valUpTo_add, show m + (a.n - m) = a.n by lia]

/-- A slice is the value of the digits it covers. -/
public theorem val_slice (a : BigNat) (lo hi : USize) (h : lo.toNat ≤ min hi.toNat a.n) :
    (slice a lo hi).val = a.valFrom lo.toNat (min hi.toNat a.n - lo.toNat) ∧
      (slice a lo hi).IsNorm := by
  have hc := (clampHi a hi).2
  unfold slice
  dsimp only
  split
  · next h' =>
    have := USize.le_iff_toNat_le.mp h'
    rw [show min hi.toNat a.n - lo.toNat = 0 by lia]
    exact ⟨rfl, BigNat.isNorm_empty⟩
  · next h' =>
    refine ⟨?_, BigNat.isNorm_normalize _⟩
    rw [BigNat.val_normalize, BigNat.val_extractDigits, hc]


public theorem BigNat.n_of_shifted (a S : BigNat) (k : Nat)
    (hS : S.bytes = a.bytes.copySlice 0 (ByteArray.replicate ((a.n + k) * 8) 0) (k * 8) (a.n * 8)) :
    S.n = a.n + k := by
  have hsz := a.n_mul_eight_le
  show S.bytes.size / 8 = _
  rw [hS, ByteArray.copySlice_eq_append]
  simp only [ByteArray.size_append, ByteArray.size_extract, ByteArray.size_data, size_replicate]
  lia

public theorem BigNat.digit_of_shifted (a S : BigNat) (k : Nat) (_hfit : (a.n + k) * 8 ≤ maxBytes)
    (hS : S.bytes = a.bytes.copySlice 0 (ByteArray.replicate ((a.n + k) * 8) 0) (k * 8) (a.n * 8))
    (p : Nat) : S.digit p = if k ≤ p ∧ p < k + a.n then a.digit (p - k) else 0 := by
  have hsz := a.n_mul_eight_le
  have hn := BigNat.n_of_shifted a S k hS
  by_cases hpn : p < a.n + k
  case neg =>
    have : ¬ (k ≤ p ∧ p < k + a.n) := by lia
    simp only [BigNat.digit, hn, hpn, this, ↓reduceIte]
  have hp' : k ≤ p ∧ p < k + a.n → p - k < a.n := by lia
  simp only [BigNat.digit, hn, hpn, ↓reduceIte]
  simp only [hS, ByteArray.readU64]
  simp (disch := first | lia | (rw [size_replicate]; lia)) only [ByteArray.getElem!_copySlice]
  by_cases hp : k ≤ p ∧ p < k + a.n
  · simp only [hp, hp' hp, and_self, ↓reduceIte]
    have e0 : 0 + (p * 8 - k * 8) = (p - k) * 8 := by lia
    have e : ∀ m, m < 8 → 0 + (p * 8 + m - k * 8) = (p - k) * 8 + m := fun m _ => by lia
    simp (disch := lia) only [ite_eq_left, e0, e]
  · simp (disch := lia) only [hp, ite_eq_right, BigNat.getElem!_replicate]
    rfl

public theorem BigNat.val_of_shifted (a S : BigNat) (k : Nat) (hfit : (a.n + k) * 8 ≤ maxBytes)
    (hS : S.bytes = a.bytes.copySlice 0 (ByteArray.replicate ((a.n + k) * 8) 0) (k * 8) (a.n * 8)) :
    S.n = a.n + k ∧ S.val = a.val * 2 ^ (64 * k) := by
  have hn := BigNat.n_of_shifted a S k hS
  have hd := BigNat.digit_of_shifted a S k hfit hS
  refine ⟨hn, ?_⟩
  have hfrom : ∀ i, i ≤ a.n → S.valFrom k i = a.valUpTo i := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [BigNat.valFrom, ih (by lia), BigNat.valUpTo, hd, ite_eq_left (by lia), show k + i - k = i by lia]
  have hlow : S.valUpTo k = 0 := by
    rw [BigNat.valUpTo_eq_of_zero S 0 k (Nat.zero_le _) (fun p _ hp => by rw [hd, ite_eq_right (by lia)])]
    rfl
  rw [BigNat.val, hn, Nat.add_comm, BigNat.valUpTo_add, hlow, hfrom a.n (Nat.le_refl _), Nat.zero_add,
    Nat.mul_comm]
  rfl

public theorem shiftDigits_ok (a : BigNat) (k : USize) (h : (a.n + k.toNat) * 8 ≤ maxBytes) :
    (shiftDigits a k).ok := by
  unfold shiftDigits
  split
  · trivial
  · trivial

public theorem val_shiftDigits (a : BigNat) (k : USize) (hok : (shiftDigits a k).ok) :
    (shiftDigits a k).get.val = a.val * 2 ^ (64 * k.toNat) ∧
      (shiftDigits a k).get.n ≤ a.n + k.toNat := by
  revert hok
  unfold shiftDigits
  split
  · next h0 =>
    intro _
    simp only [Res.pure_get]
    have : a.n = 0 := by have := a.usize_toNat; simp at h0; rw [h0] at this; simpa using this.symm
    have hv : a.val = 0 := by rw [BigNat.val, this]; rfl
    exact ⟨by rw [hv, Nat.zero_mul], by lia⟩
  · split
    case isFalse => exact False.elim
    rename_i h
    intro _
    simp only [Res.pure_get]
    have := maxBytes_lt
    have hk : (a.usize + k).toNat = a.n + k.toNat := by
      rw [toNat_add_of_lt_size (by rw [a.usize_toNat]; lia), a.usize_toNat]
    constructor
    · refine (BigNat.val_of_shifted a _ k.toNat h ?_).2
      simp only [BigNat.bytes_zeros, hk, BigNat.shiftLeft_toNat k (by lia),
        BigNat.shiftLeft_toNat a.usize (by rw [a.usize_toNat]; lia), a.usize_toNat]
    · refine Nat.le_of_eq (BigNat.val_of_shifted a _ k.toNat h ?_).1
      simp only [BigNat.bytes_zeros, hk, BigNat.shiftLeft_toNat k (by lia),
        BigNat.shiftLeft_toNat a.usize (by rw [a.usize_toNat]; lia), a.usize_toNat]

public theorem mul_lt_pow32 (x y m n : Nat) (hx : x < 2 ^ (64 * m)) (hy : y < 2 ^ (64 * n)) :
    x * y < 2 ^ (64 * (m + n)) := by
  rw [Nat.mul_add, Nat.pow_add]
  calc x * y ≤ x * (2 ^ (64 * n) - 1) := Nat.mul_le_mul_left _ (by lia)
    _ < 2 ^ (64 * m) * 2 ^ (64 * n) := by
      have h1 : x * (2 ^ (64 * n) - 1) ≤ (2 ^ (64 * m) - 1) * (2 ^ (64 * n) - 1) :=
        Nat.mul_le_mul_right _ (by lia)
      have h2 : (2 ^ (64 * m) - 1) * (2 ^ (64 * n) - 1) < 2 ^ (64 * m) * 2 ^ (64 * n) := by
        have := Nat.two_pow_pos (64 * m); have := Nat.two_pow_pos (64 * n)
        calc (2 ^ (64 * m) - 1) * (2 ^ (64 * n) - 1) ≤ (2 ^ (64 * m) - 1) * 2 ^ (64 * n) :=
              Nat.mul_le_mul_left _ (by lia)
          _ < 2 ^ (64 * m) * 2 ^ (64 * n) := Nat.mul_lt_mul_of_pos_right (by lia) (by lia)
      lia

/-- A normalized product has at most as many digits as its factors together. -/
public theorem n_le_of_mul (P x y : BigNat) (hP : P.IsNorm) (hv : P.val = x.val * y.val) : P.n ≤ x.n + y.n :=
  P.n_le_of_val_lt hP _ (by rw [hv]; exact mul_lt_pow32 _ _ _ _ x.val_lt y.val_lt)

public theorem pow64_split (a b c : Nat) (h : a = b + c) : 2 ^ (64 * a) = 2 ^ (64 * b) * 2 ^ (64 * c) := by
  rw [h, Nat.mul_add, Nat.pow_add]

public theorem BigNat.valUpTo_eq_mod (a : BigNat) (m : Nat) : a.valUpTo m = a.val % 2 ^ (64 * m) := by
  by_cases hm : m ≤ a.n
  · rw [a.val_eq_valUpTo_add_valFrom m hm, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (a.valUpTo_lt m)]
  · rw [a.valUpTo_of_n_le m (by lia), Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.val_lt
      (Nat.pow_le_pow_right (by decide) (by lia)))]

public theorem BigNat.valFrom_eq (a : BigNat) (m i : Nat) :
    a.valFrom m i = a.val / 2 ^ (64 * m) % 2 ^ (64 * i) := by
  have h := a.valUpTo_add m i
  rw [a.valUpTo_eq_mod, a.valUpTo_eq_mod, pow64_split (m + i) m i rfl] at h
  rw [← Nat.mod_mul_right_div_self, h, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)), Nat.zero_add]

public theorem BigNat.val_eq_zero_of_n (a : BigNat) (h : a.n = 0) : a.val = 0 := by
  rw [BigNat.val, h]; rfl

public theorem val_slice' (a : BigNat) (lo hi : USize) (h : lo.toNat ≤ hi.toNat) :
    (slice a lo hi).val = a.val / 2 ^ (64 * lo.toNat) % 2 ^ (64 * (hi.toNat - lo.toNat)) ∧
      (slice a lo hi).IsNorm := by
  by_cases hn : lo.toNat ≤ a.n
  · obtain ⟨v, nm⟩ := val_slice a lo hi (by lia)
    refine ⟨?_, nm⟩
    rw [v, BigNat.valFrom_eq]
    by_cases hh : hi.toNat ≤ a.n
    · rw [Nat.min_eq_left hh]
    · rw [Nat.min_eq_right (by lia)]
      have : a.val / 2 ^ (64 * lo.toNat) < 2 ^ (64 * (a.n - lo.toNat)) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
        exact Nat.lt_of_lt_of_le a.val_lt (Nat.pow_le_pow_right (by decide) (by lia))
      rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le this
        (Nat.pow_le_pow_right (by decide) (by lia)))]
  · have hs := n_slice_le a lo hi
    have h0 : (slice a lo hi).n = 0 := by lia
    refine ⟨?_, Or.inl h0⟩
    rw [BigNat.val_eq_zero_of_n _ h0]
    have : a.val / 2 ^ (64 * lo.toNat) = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le a.val_lt
      (Nat.pow_le_pow_right (by decide) (by lia)))
    rw [this, Nat.zero_mod]

end Lean.Runtime.Big
