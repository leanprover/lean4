module

import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Wide
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
public import Verif.Init.Data.Nat.Big.Div

/-! Correctness of Karatsuba multiplication. -/

namespace ByteArray

public theorem getElem!_extract' (b : ByteArray) (s e i : Nat) :
    (b.extract s e)[i]! = if i < min e b.size - s then b[s + i]! else 0 := by
  by_cases h : i < min e b.size - s
  · rw [ite_eq_left h, getElem!_pos (b.extract s e) i (by rw [size_extract]; exact h),
      getElem!_pos b (s + i) (by omega), getElem_extract]
  · rw [ite_eq_right h, getElem!_neg (b.extract s e) i (by rw [size_extract]; exact h)]; rfl

public theorem getElem!_append' (a b : ByteArray) (i : Nat) :
    (a ++ b)[i]! = if i < a.size then a[i]! else b[i - a.size]! := by
  by_cases h : i < a.size
  · rw [ite_eq_left h, getElem!_pos (a ++ b) i (by rw [size_append]; omega), getElem!_pos a i h,
      getElem_append_left h]
  · rw [ite_eq_right h]
    by_cases h' : i < (a ++ b).size
    · rw [getElem!_pos (a ++ b) i h', getElem!_pos b (i - a.size) (by rw [size_append] at h'; omega),
        getElem_append_right (by omega)]
    · rw [getElem!_neg (a ++ b) i h', getElem!_neg b (i - a.size) (by rw [size_append] at h'; omega)]

public theorem getElem!_copySlice (src : ByteArray) (so : Nat) (dst : ByteArray) (dO len : Nat)
    (h1 : so + len ≤ src.size) (h2 : dO + len ≤ dst.size) (i : Nat) :
    (src.copySlice so dst dO len)[i]! =
      if dO ≤ i ∧ i < dO + len then src[so + (i - dO)]! else dst[i]! := by
  rw [copySlice_eq_append, getElem!_append', getElem!_append', getElem!_extract', getElem!_extract',
    getElem!_extract']
  simp only [size_data, size_append, size_extract]
  have e1 : min dO dst.size = dO := by omega
  have e2 : min (so + len) src.size = so + len := by omega
  have e3 : min len (src.size - so) = len := by omega
  simp only [e1, e2, e3, Nat.sub_zero, Nat.min_self, Nat.zero_add, Nat.add_sub_cancel_left]
  by_cases hA : i < dO
  · rw [ite_eq_left (show i < dO + len by omega), ite_eq_left hA, ite_eq_right (show ¬(dO ≤ i ∧ i < dO + len) by omega)]
    rw [ite_eq_left hA]
  · by_cases hB : i < dO + len
    · rw [ite_eq_left hB, ite_eq_right hA, ite_eq_left (show i - dO < len by omega), ite_eq_left ⟨by omega, hB⟩]
    · rw [ite_eq_right hB, ite_eq_right (show ¬(dO ≤ i ∧ i < dO + len) by omega)]
      by_cases hC : i - (dO + len) < dst.size - (dO + len)
      · rw [ite_eq_left hC, show dO + len + (i - (dO + len)) = i by omega]
      · rw [ite_eq_right hC, getElem!_neg dst i (by omega)]; rfl

end ByteArray

namespace Lean.Runtime.Big

public theorem BigNat.digit_extractDigits (a : BigNat) (lo hi h1 h2) (p : Nat) :
    (extractDigits a lo hi h1 h2).digit p =
      if p < hi.toNat - lo.toNat then a.digit (lo.toNat + p) else 0 := by
  have := maxBytes_lt; have := a.n_le; have := a.n_mul_eight_le
  have hs : min (hi.toNat * 8) a.bytes.size - lo.toNat * 8 = (hi.toNat - lo.toNat) * 8 := by omega
  have hn := n_extractDigits a lo hi h1 h2
  by_cases hp : p < hi.toNat - lo.toNat
  · have ha : lo.toNat + p < a.n := by omega
    simp only [BigNat.digit, hn, hp, ha, ↓reduceIte]
    simp only [extractDigits, ByteArray.readU64, ByteArray.getElem!_extract',
      shiftLeft_toNat lo (by omega), shiftLeft_toNat hi (by omega), hs]
    have e0 : lo.toNat * 8 + p * 8 = (lo.toNat + p) * 8 := by omega
    have e : ∀ m, lo.toNat * 8 + (p * 8 + m) = (lo.toNat + p) * 8 + m := fun m => by omega
    simp (disch := omega) only [ite_eq_left, e0, e]
  · simp only [BigNat.digit, hn, hp, ↓reduceIte]

public theorem BigNat.valUpTo_extractDigits (a : BigNat) (lo hi h1 h2) (k : Nat) (hk : k ≤ hi.toNat - lo.toNat) :
    (extractDigits a lo hi h1 h2).valUpTo k = a.valFrom lo.toNat k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [BigNat.valUpTo, ih (by omega), BigNat.digit_extractDigits, ite_eq_left (by omega), BigNat.valFrom]

public theorem BigNat.val_extractDigits (a : BigNat) (lo hi h1 h2) :
    (extractDigits a lo hi h1 h2).val = a.valFrom lo.toNat (hi.toNat - lo.toNat) := by
  rw [BigNat.val, n_extractDigits, BigNat.valUpTo_extractDigits _ _ _ _ _ _ (Nat.le_refl _)]

public theorem BigNat.n_le_of_val_lt (x : BigNat) (hx : x.IsNorm) (k : Nat) (h : x.val < 2 ^ (64 * k)) :
    x.n ≤ k := by
  rcases Nat.eq_zero_or_pos x.n with h0 | h0
  · omega
  · have := x.pow_le_val hx h0
    have : 2 ^ (64 * (x.n - 1)) < 2 ^ (64 * k) := Nat.lt_of_le_of_lt this h
    have := (Nat.pow_lt_pow_iff_right (by omega)).mp this
    omega

public theorem BigNat.valFrom_zero (a : BigNat) (k : Nat) : a.valFrom 0 k = a.valUpTo k := by
  have := a.valUpTo_add 0 k
  simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.one_mul] at this
  rw [this, show a.valUpTo 0 = 0 from rfl, Nat.zero_add]

public theorem BigNat.val_eq_valUpTo_add_valFrom (a : BigNat) (m : Nat) (hm : m ≤ a.n) :
    a.val = a.valUpTo m + 2 ^ (64 * m) * a.valFrom m (a.n - m) := by
  rw [BigNat.val, ← BigNat.valUpTo_add, show m + (a.n - m) = a.n by omega]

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
    rw [show min hi.toNat a.n - lo.toNat = 0 by omega]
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
  omega

public theorem BigNat.digit_of_shifted (a S : BigNat) (k : Nat) (_hfit : (a.n + k) * 8 ≤ maxBytes)
    (hS : S.bytes = a.bytes.copySlice 0 (ByteArray.replicate ((a.n + k) * 8) 0) (k * 8) (a.n * 8))
    (p : Nat) : S.digit p = if k ≤ p ∧ p < k + a.n then a.digit (p - k) else 0 := by
  have hsz := a.n_mul_eight_le
  have hn := BigNat.n_of_shifted a S k hS
  by_cases hpn : p < a.n + k
  case neg =>
    have : ¬ (k ≤ p ∧ p < k + a.n) := by omega
    simp only [BigNat.digit, hn, hpn, this, ↓reduceIte]
  have hp' : k ≤ p ∧ p < k + a.n → p - k < a.n := by omega
  simp only [BigNat.digit, hn, hpn, ↓reduceIte]
  simp only [hS, ByteArray.readU64]
  simp (disch := first | omega | (rw [size_replicate]; omega)) only [ByteArray.getElem!_copySlice]
  by_cases hp : k ≤ p ∧ p < k + a.n
  · simp only [hp, hp' hp, and_self, ↓reduceIte]
    have e0 : 0 + (p * 8 - k * 8) = (p - k) * 8 := by omega
    have e : ∀ m, m < 8 → 0 + (p * 8 + m - k * 8) = (p - k) * 8 + m := fun m _ => by omega
    simp (disch := omega) only [ite_eq_left, e0, e]
  · simp (disch := omega) only [hp, ite_eq_right, ite_false, BigNat.getElem!_replicate]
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
      rw [BigNat.valFrom, ih (by omega), BigNat.valUpTo, hd, ite_eq_left (by omega), show k + i - k = i by omega]
  have hlow : S.valUpTo k = 0 := by
    rw [BigNat.valUpTo_eq_of_zero S 0 k (Nat.zero_le _) (fun p _ hp => by rw [hd, ite_eq_right (by omega)])]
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
    exact ⟨by rw [hv, Nat.zero_mul], by omega⟩
  · split
    case isFalse => exact False.elim
    rename_i h
    intro _
    simp only [Res.pure_get]
    have := maxBytes_lt
    have hk : (a.usize + k).toNat = a.n + k.toNat := by
      rw [toNat_add_of_lt_size (by rw [a.usize_toNat]; omega), a.usize_toNat]
    constructor
    · refine (BigNat.val_of_shifted a _ k.toNat h ?_).2
      simp only [BigNat.bytes_zeros, hk, BigNat.shiftLeft_toNat k (by omega),
        BigNat.shiftLeft_toNat a.usize (by rw [a.usize_toNat]; omega), a.usize_toNat]
    · refine Nat.le_of_eq (BigNat.val_of_shifted a _ k.toNat h ?_).1
      simp only [BigNat.bytes_zeros, hk, BigNat.shiftLeft_toNat k (by omega),
        BigNat.shiftLeft_toNat a.usize (by rw [a.usize_toNat]; omega), a.usize_toNat]

public theorem mul_lt_pow32 (x y m n : Nat) (hx : x < 2 ^ (64 * m)) (hy : y < 2 ^ (64 * n)) :
    x * y < 2 ^ (64 * (m + n)) := by
  rw [Nat.mul_add, Nat.pow_add]
  calc x * y ≤ x * (2 ^ (64 * n) - 1) := Nat.mul_le_mul_left _ (by omega)
    _ < 2 ^ (64 * m) * 2 ^ (64 * n) := by
      have h1 : x * (2 ^ (64 * n) - 1) ≤ (2 ^ (64 * m) - 1) * (2 ^ (64 * n) - 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : (2 ^ (64 * m) - 1) * (2 ^ (64 * n) - 1) < 2 ^ (64 * m) * 2 ^ (64 * n) := by
        have := Nat.two_pow_pos (64 * m); have := Nat.two_pow_pos (64 * n)
        calc (2 ^ (64 * m) - 1) * (2 ^ (64 * n) - 1) ≤ (2 ^ (64 * m) - 1) * 2 ^ (64 * n) :=
              Nat.mul_le_mul_left _ (by omega)
          _ < 2 ^ (64 * m) * 2 ^ (64 * n) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      omega

/-- A normalized product has at most as many digits as its factors together. -/
public theorem n_le_of_mul (P x y : BigNat) (hP : P.IsNorm) (hv : P.val = x.val * y.val) : P.n ≤ x.n + y.n :=
  P.n_le_of_val_lt hP _ (by rw [hv]; exact mul_lt_pow32 _ _ _ _ x.val_lt y.val_lt)

/-- Karatsuba multiplication computes the product unless it runs out of memory. -/
public theorem val_mul (a b : BigNat) (ha : a.IsNorm) (hb : b.IsNorm) (hok : (mul a b).ok) :
    (mul a b).get.val = a.val * b.val ∧ (mul a b).get.IsNorm := by
  fun_induction mul a b
  · rename_i a b _ ih
    obtain ⟨h1, h2⟩ := ih hb ha hok
    exact ⟨by rw [h1, Nat.mul_comm], h2⟩
  · exact val_mulBasecase _ _ hok
  · rename_i a b _ _ hla hlb h1 h2 m hm a0 a1 ha0 ha1 hbm ih2 ih1
    simp only [Res.bind_ok, Res.bind_get] at hok ⊢
    obtain ⟨ok1, okS, ok0, okR⟩ := hok
    have hbm' : b.n ≤ m.toNat := by have := USize.le_iff_toNat_le.mp hbm; omega
    obtain ⟨va0, na0⟩ : a0.val = a.valUpTo m.toNat ∧ a0.IsNorm := by
      have := val_slice a 0 m (by simp)
      rwa [USize.toNat_zero, Nat.sub_zero, show min m.toNat a.n = m.toNat by omega,
        BigNat.valFrom_zero] at this
    obtain ⟨va1, na1⟩ : a1.val = a.valFrom m.toNat (a.n - m.toNat) ∧ a1.IsNorm := by
      have := val_slice a m a.usize (by omega)
      rwa [show min a.usize.toNat a.n = a.n by omega] at this
    have hsplit := a.val_eq_valUpTo_add_valFrom m.toNat (by omega)
    rw [← va0, ← va1] at hsplit
    obtain ⟨vP1, -⟩ := ih2 na1 hb ok1
    obtain ⟨vP0, -⟩ := ih1 na0 hb ok0
    obtain ⟨vS, -⟩ := val_shiftDigits _ m okS
    obtain ⟨vR, nR⟩ := val_add _ _ okR
    refine ⟨?_, nR⟩
    rw [vR, vS, vP1, vP0, hsplit]
    generalize 2 ^ (64 * m.toNat) = X
    grind
  · rename_i a b _ _ hla hlb h1 h2 m hm a0 a1 ha0 ha1 hbm b0 b1 hb0 hb1 ih3 ih2 ih1
    simp only [Res.bind_ok, Res.bind_get, Res.attach_ok, Res.attach_get] at hok ⊢
    obtain ⟨ok0, ok2, okA, okB, okM, okS2, okS1, okT, okR⟩ := hok
    have hbm' : m.toNat < b.n := by have := not_le_toNat hbm; omega
    obtain ⟨va0, na0⟩ : a0.val = a.valUpTo m.toNat ∧ a0.IsNorm := by
      have := val_slice a 0 m (by simp)
      rwa [USize.toNat_zero, Nat.sub_zero, show min m.toNat a.n = m.toNat by omega,
        BigNat.valFrom_zero] at this
    obtain ⟨va1, na1⟩ : a1.val = a.valFrom m.toNat (a.n - m.toNat) ∧ a1.IsNorm := by
      have := val_slice a m a.usize (by omega)
      rwa [show min a.usize.toNat a.n = a.n by omega] at this
    obtain ⟨vb0, nb0⟩ : b0.val = b.valUpTo m.toNat ∧ b0.IsNorm := by
      have := val_slice b 0 m (by simp)
      rwa [USize.toNat_zero, Nat.sub_zero, show min m.toNat b.n = m.toNat by omega,
        BigNat.valFrom_zero] at this
    obtain ⟨vb1, nb1⟩ : b1.val = b.valFrom m.toNat (b.n - m.toNat) ∧ b1.IsNorm := by
      have := val_slice b m b.usize (by omega)
      rwa [show min b.usize.toNat b.n = b.n by omega] at this
    have hsa := a.val_eq_valUpTo_add_valFrom m.toNat (by omega)
    have hsb := b.val_eq_valUpTo_add_valFrom m.toNat (by omega)
    rw [← va0, ← va1] at hsa
    rw [← vb0, ← vb1] at hsb
    obtain ⟨vz0, nz0⟩ := ih3 na0 nb0 ok0
    obtain ⟨vz2, nz2⟩ := ih2 na1 nb1 ok2
    obtain ⟨vA, nA⟩ := val_add a0 a1 okA
    obtain ⟨vB, nB⟩ := val_add b0 b1 okB
    obtain ⟨vM, nM⟩ := ih1 _ rfl _ rfl nA nB okM
    obtain ⟨vD, nD⟩ := val_sub _ _ nM nz0
    obtain ⟨vz1, -⟩ := val_sub _ _ nD nz2
    rw [vD] at vz1
    -- the Karatsuba identity: the middle product is `a0 * b1 + a1 * b0`
    have hz1 : (mul (add a0 a1).get (add b0 b1).get).get.val - (mul a0 b0).get.val -
        (mul a1 b1).get.val = a0.val * b1.val + a1.val * b0.val := by
      rw [vM, vA, vB, vz0, vz2]
      have e : (a0.val + a1.val) * (b0.val + b1.val) =
          a0.val * b0.val + a0.val * b1.val + a1.val * b0.val + a1.val * b1.val := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      rw [e]; omega
    have hm2 : (m <<< 1).toNat = 2 * m.toNat := by
      have h1' : (1 : USize).toNat % System.Platform.numBits = 1 := by
        rcases System.Platform.numBits_eq with h | h <;> simp [h]
      have := maxBytes_lt; have := a.n_le
      rw [USize.toNat_shiftLeft, h1', Nat.shiftLeft_eq, ← USize.size_eq_two_pow,
        Nat.mod_eq_of_lt (by omega)]
      omega
    obtain ⟨vS2, -⟩ := val_shiftDigits _ _ okS2
    obtain ⟨vS1, -⟩ := val_shiftDigits _ _ okS1
    obtain ⟨vT, -⟩ := val_add _ _ okT
    obtain ⟨vR, nR⟩ := val_add _ _ okR
    refine ⟨?_, nR⟩
    rw [vR, vT, vS2, vS1, vz1, hz1, vz0, vz2, hsa, hsb, hm2,
      show 64 * (2 * m.toNat) = 64 * m.toNat + 64 * m.toNat by omega, Nat.pow_add]
    generalize 2 ^ (64 * m.toNat) = X
    grind

/-- Karatsuba multiplication does not run out of memory if the product fits into `maxBytes`. -/
public theorem mul_ok (a b : BigNat) (ha : a.IsNorm) (hb : b.IsNorm)
    (h : (a.n + b.n + 1) * 8 ≤ maxBytes) : (mul a b).ok := by
  fun_induction mul a b
  · rename_i a b _ ih
    exact ih hb ha (by omega)
  · exact mulBasecase_ok _ _ (by omega)
  · rename_i a b _ _ hla hlb h1 h2 m hm a0 a1 ha0 ha1 hbm ih2 ih1
    simp only [Res.bind_ok]
    have hbm' : b.n ≤ m.toNat := by have := USize.le_iff_toNat_le.mp hbm; omega
    have na0 : a0.IsNorm := (val_slice a 0 m (by simp)).2
    have na1 : a1.IsNorm := (val_slice a m a.usize (by omega)).2
    have sa0 : a0.n ≤ m.toNat := by have := ha0.1; simp at this; exact this
    have sa1 : a1.n ≤ a.n - m.toNat := ha1.2
    have ok1 := ih2 na1 hb (by omega)
    have ok0 := ih1 na0 hb (by omega)
    obtain ⟨vP1, nP1⟩ := val_mul _ _ na1 hb ok1
    obtain ⟨vP0, nP0⟩ := val_mul _ _ na0 hb ok0
    have sP1 := n_le_of_mul _ _ _ nP1 vP1
    have sP0 := n_le_of_mul _ _ _ nP0 vP0
    have okS := shiftDigits_ok (mul a1 b).get m (by omega)
    obtain ⟨-, sS⟩ := val_shiftDigits _ m okS
    exact ⟨ok1, okS, ok0, add_ok _ _ (by omega)⟩
  · rename_i a b _ _ hla hlb h1 h2 m hm a0 a1 ha0 ha1 hbm b0 b1 hb0 hb1 ih3 ih2 ih1
    simp only [Res.bind_ok, Res.attach_ok, Res.attach_get]
    have e64 : (64 : USize).toNat = 64 := by
      rcases System.Platform.numBits_eq with h | h <;> simp [USize.toNat_ofNat, h]
    rw [e64] at h2
    have hbm' : m.toNat < b.n := by have := not_le_toNat hbm; omega
    have na0 : a0.IsNorm := (val_slice a 0 m (by simp)).2
    have na1 : a1.IsNorm := (val_slice a m a.usize (by omega)).2
    have nb0 : b0.IsNorm := (val_slice b 0 m (by simp)).2
    have nb1 : b1.IsNorm := (val_slice b m b.usize (by omega)).2
    have sa0 : a0.n ≤ m.toNat := by have := ha0.1; simp at this; exact this
    have sa1 : a1.n ≤ a.n - m.toNat := ha1.2
    have sb0 : b0.n ≤ m.toNat := by have := hb0.1; simp at this; exact this
    have sb1 : b1.n ≤ b.n - m.toNat := hb1.2
    have ok0 := ih3 na0 nb0 (by omega)
    have ok2 := ih2 na1 nb1 (by omega)
    have okA := add_ok a0 a1 (by omega)
    have okB := add_ok b0 b1 (by omega)
    obtain ⟨vz0, nz0⟩ := val_mul _ _ na0 nb0 ok0
    obtain ⟨vz2, nz2⟩ := val_mul _ _ na1 nb1 ok2
    have sz0 := n_le_of_mul _ _ _ nz0 vz0
    have sz2 := n_le_of_mul _ _ _ nz2 vz2
    obtain ⟨vA, nA⟩ := val_add a0 a1 okA
    obtain ⟨vB, nB⟩ := val_add b0 b1 okB
    have sA := n_add_le a0 a1
    have sB := n_add_le b0 b1
    have okM := ih1 _ rfl _ rfl nA nB (by omega)
    refine ⟨ok0, ok2, okA, okB, okM, ?_⟩
    have hm2 : (m <<< 1).toNat = 2 * m.toNat := by
      have h1' : (1 : USize).toNat % System.Platform.numBits = 1 := by
        rcases System.Platform.numBits_eq with h | h <;> simp [h]
      have := maxBytes_lt; have := a.n_le
      rw [USize.toNat_shiftLeft, h1', Nat.shiftLeft_eq, ← USize.size_eq_two_pow,
        Nat.mod_eq_of_lt (by omega)]
      omega
    obtain ⟨vM, nM⟩ := val_mul _ _ nA nB okM
    obtain ⟨vD, nD⟩ := val_sub _ _ nM nz0
    generalize hz1 : sub (sub (mul (add a0 a1).get (add b0 b1).get).get (mul a0 b0).get)
      (mul a1 b1).get = z1
    obtain ⟨vz1, nz1⟩ := val_sub _ _ nD nz2
    rw [hz1, vD] at vz1
    rw [hz1] at nz1
    have hz1v : z1.val = a0.val * b1.val + a1.val * b0.val := by
      rw [vz1, vM, vA, vB, vz0, vz2]
      have e : (a0.val + a1.val) * (b0.val + b1.val) =
          a0.val * b0.val + a0.val * b1.val + a1.val * b0.val + a1.val * b1.val := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      rw [e]; omega
    have hsa := a.val_eq_valUpTo_add_valFrom m.toNat (by omega)
    have hsb := b.val_eq_valUpTo_add_valFrom m.toNat (by omega)
    have va0 : a0.val = a.valUpTo m.toNat := by
      have := (val_slice a 0 m (by simp)).1
      rwa [USize.toNat_zero, Nat.sub_zero, show min m.toNat a.n = m.toNat by omega,
        BigNat.valFrom_zero] at this
    have va1 : a1.val = a.valFrom m.toNat (a.n - m.toNat) := by
      have := (val_slice a m a.usize (by omega)).1
      rwa [show min a.usize.toNat a.n = a.n by omega] at this
    have vb0 : b0.val = b.valUpTo m.toNat := by
      have := (val_slice b 0 m (by simp)).1
      rwa [USize.toNat_zero, Nat.sub_zero, show min m.toNat b.n = m.toNat by omega,
        BigNat.valFrom_zero] at this
    have vb1 : b1.val = b.valFrom m.toNat (b.n - m.toNat) := by
      have := (val_slice b m b.usize (by omega)).1
      rwa [show min b.usize.toNat b.n = b.n by omega] at this
    rw [← va0, ← va1] at hsa
    rw [← vb0, ← vb1] at hsb
    have hab : a.val * b.val = (mul a1 b1).get.val * 2 ^ (64 * (2 * m.toNat)) +
        z1.val * 2 ^ (64 * m.toNat) + (mul a0 b0).get.val := by
      rw [hz1v, vz0, vz2, hsa, hsb, show 64 * (2 * m.toNat) = 64 * m.toNat + 64 * m.toNat by omega,
        Nat.pow_add]
      generalize 2 ^ (64 * m.toNat) = X
      grind
    have habl := mul_lt_pow32 _ _ _ _ a.val_lt b.val_lt
    -- the shifted middle product fits below the full product
    have sz1 : z1.n + m.toNat ≤ a.n + b.n := by
      have : z1.val < 2 ^ (64 * (a.n + b.n - m.toNat)) := by
        have h3 : z1.val * 2 ^ (64 * m.toNat) <
            2 ^ (64 * (a.n + b.n - m.toNat)) * 2 ^ (64 * m.toNat) := by
          rw [← Nat.pow_add,
            show 64 * (a.n + b.n - m.toNat) + 64 * m.toNat = 64 * (a.n + b.n) by omega]
          omega
        exact Nat.lt_of_mul_lt_mul_right h3
      have := z1.n_le_of_val_lt nz1 _ this
      omega
    have okS2 := shiftDigits_ok (mul a1 b1).get (m <<< 1) (by rw [hm2]; omega)
    have okS1 := shiftDigits_ok z1 m (by omega)
    obtain ⟨vS2, sS2⟩ := val_shiftDigits _ _ okS2
    obtain ⟨vS1, sS1⟩ := val_shiftDigits _ _ okS1
    rw [hm2] at vS2 sS2
    have okT := add_ok (shiftDigits (mul a1 b1).get (m <<< 1)).get (shiftDigits z1 m).get
      (by omega)
    obtain ⟨vT, nT⟩ := val_add _ _ okT
    have sT : (add (shiftDigits (mul a1 b1).get (m <<< 1)).get (shiftDigits z1 m).get).get.n ≤
        a.n + b.n := by
      refine (BigNat.n_le_of_val_lt _ nT _ ?_)
      rw [vT, vS2, vS1]
      omega
    exact ⟨okS2, okS1, okT, add_ok _ _ (by omega)⟩

end Lean.Runtime.Big
