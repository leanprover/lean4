module

import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Wide
import Init.Data.ByteArray.Wide.Lemmas
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
public import Init.Data.Nat.Big

/-! The value of a magnitude and the correctness of addition, subtraction, comparison, shifts, bitwise operations and single-digit operations. -/

namespace ByteArray

/-- The little-endian 64-bit value at byte offset `i`, reading bytes past the end as `0`. -/
@[expose] public def readU64 (a : ByteArray) (i : Nat) : UInt64 :=
  a[i]!.toUInt64 ||| a[i + 1]!.toUInt64 <<< 8 ||| a[i + 2]!.toUInt64 <<< 16 |||
    a[i + 3]!.toUInt64 <<< 24 ||| a[i + 4]!.toUInt64 <<< 32 ||| a[i + 5]!.toUInt64 <<< 40 |||
    a[i + 6]!.toUInt64 <<< 48 ||| a[i + 7]!.toUInt64 <<< 56

public theorem readU64_eq_getUInt64LE (a : ByteArray) (i : Nat) (h : i + 8 ≤ a.size) :
    a.readU64 i = a.getUInt64LE i h := by
  apply UInt64.toBitVec_inj.mp
  ext j hj
  have hb : a[i + j / 8]'(by lia) = a[i + j / 8]! := (getElem!_pos a _ (by lia)).symm
  simp only [getUInt64LE, UInt64.toBitVec_ofBitVec, getElem_getBitVecLE (show j < 8 * 8 by lia), hb,
    readU64, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64,
    BitVec.getElem_or, BitVec.shiftLeft_eq', BitVec.getElem_shiftLeft, BitVec.getElem_setWidth]
  rw [← BitVec.getLsbD_eq_getElem]
  have hr : j % 8 = j - 8 * (j / 8) := by lia
  have : ∀ (b : UInt8) (n : Nat), 8 ≤ n → b.toBitVec.getLsbD n = false :=
    fun b n hn => BitVec.getLsbD_of_ge _ _ hn
  rcases (by lia : j / 8 = 0 ∨ j / 8 = 1 ∨ j / 8 = 2 ∨ j / 8 = 3 ∨ j / 8 = 4 ∨ j / 8 = 5 ∨
    j / 8 = 6 ∨ j / 8 = 7) with hk | hk | hk | hk | hk | hk | hk | hk <;>
  simp [hk, hr, UInt64.toBitVec_ofNat] <;>
  simp (disch := lia) only [decide_eq_true, decide_eq_false, this, Bool.not_true, Bool.not_false,
    Bool.false_and, Bool.true_and, Bool.or_false, Bool.false_or]

public theorem ugetUInt64LE_eq (a : ByteArray) (i : USize) (h) :
    a.ugetUInt64LE i h = a.readU64 i.toNat := by
  rw [ugetUInt64LE_eq_getUInt64LE, readU64_eq_getUInt64LE]

public theorem or_shift_eq_add (a b i : Nat) (hb : b < 2 ^ i) : a * 2 ^ i ||| b = a * 2 ^ i + b := by
  rw [← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt hb]

public theorem readU64_usetUInt64LE_self (a : ByteArray) (i : USize) (v : UInt64) (h) :
    (a.usetUInt64LE i v h).readU64 i.toNat = v := by
  rw [usetUInt64LE_eq_setUInt64LE, readU64_eq_getUInt64LE _ _ (by simpa using h),
    getUInt64LE_setUInt64LE_self]

public theorem readU64_usetUInt64LE_of_disjoint (a : ByteArray) (i : USize) (v : UInt64) (h) (j : Nat)
    (hij : j + 8 ≤ i.toNat ∨ i.toNat + 8 ≤ j) :
    (a.usetUInt64LE i v h).readU64 j = a.readU64 j := by
  rw [usetUInt64LE_eq_setUInt64LE, ← setUInt64LE!_eq_setUInt64LE]
  simp (disch := lia) only [readU64, getElem!_setUInt64LE!_of_outside]

end ByteArray

namespace Lean.Runtime.Big

/-! ## Digit arithmetic -/

public theorem two_pow_64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl

public theorem toNat_ite_01 (c : Prop) [Decidable c] :
    (if c then (1 : UInt64) else 0).toNat = if c then 1 else 0 := by
  split <;> rfl

public theorem toNat_addc_fst (a b k : UInt64) :
    (addc a b k).1.toNat = (a.toNat + b.toNat + k.toNat) % 2 ^ 64 := by
  simp only [addc, UInt64.toNat_add, two_pow_64]
  lia

public theorem toNat_addc_snd (a b k : UInt64) :
    (addc a b k).2.toNat = (a.toNat + b.toNat + k.toNat) / 2 ^ 64 := by
  have := a.toNat_lt; have := b.toNat_lt; have := k.toNat_lt
  simp only [addc, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, toNat_ite_01, two_pow_64] at *
  split <;> split <;> (try simp only [UInt64.toNat_ofNat']) <;> lia

/-- One borrowing step: `x + k' 2^64 = y + k + s` for the stored digit `s` and new borrow `k'`. -/
public theorem subb_spec (x y k : UInt64) (hk : k.toNat < 2) :
    x.toNat + (subb x y k).2.toNat * 2 ^ 64 = y.toNat + k.toNat + (subb x y k).1.toNat ∧
      (subb x y k).2.toNat < 2 := by
  have := x.toNat_lt; have := y.toNat_lt
  simp only [subb, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, UInt64.toNat_add, toNat_ite_01,
    two_pow_64] at *
  split <;> split <;> (try simp only [UInt64.toNat_ofNat']) <;> lia

public theorem mul_step (x v d k : Nat) (hx : x < 2 ^ 64) (hv : v < 2 ^ 64) (hd : d < 2 ^ 64)
    (hk : k < 2 ^ 64) : x * v + d + k < 2 ^ 128 := by
  have : x * v ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by lia) (by lia)
  have : (2 : Nat) ^ 128 = 340282366920938463463374607431768211456 := rfl
  rw [two_pow_64] at *
  lia

public theorem toNat_mulAdd (a b c k : UInt64) :
    (mulAdd a b c k).1.toNat = (a.toNat * b.toNat + c.toNat + k.toNat) % 2 ^ 64 ∧
      (mulAdd a b c k).2.toNat = (a.toNat * b.toNat + c.toNat + k.toNat) / 2 ^ 64 := by
  have hb := mul_step a.toNat b.toNat c.toNat k.toNat a.toNat_lt b.toNat_lt c.toNat_lt k.toNat_lt
  have hP := UInt64.toNat_mulHi_mul_add a b
  have := c.toNat_lt; have := k.toNat_lt; have := (a * b).toNat_lt; have := (a.mulHi b).toNat_lt
  simp only [mulAdd, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, toNat_ite_01, two_pow_64] at *
  generalize a.toNat * b.toNat = P at *
  generalize (a * b).toNat = L at *
  generalize (a.mulHi b).toNat = H at *
  have : (2 : Nat) ^ 128 = 340282366920938463463374607431768211456 := rfl
  rw [this] at hb
  split <;> split <;> (try simp only [UInt64.toNat_ofNat']) <;> lia

public theorem toNat_mulAdd_fst (a b c k : UInt64) :
    (mulAdd a b c k).1.toNat = (a.toNat * b.toNat + c.toNat + k.toNat) % 2 ^ 64 :=
  (toNat_mulAdd a b c k).1

public theorem toNat_mulAdd_snd (a b c k : UInt64) :
    (mulAdd a b c k).2.toNat = (a.toNat * b.toNat + c.toNat + k.toNat) / 2 ^ 64 :=
  (toNat_mulAdd a b c k).2

public theorem toNat_divStep_fst (r a d : UInt64) (hr : r.toNat < d.toNat) :
    (divStep r a d).1.toNat = (r.toNat * 2 ^ 64 + a.toNat) / d.toNat :=
  UInt64.toNat_divWide hr

public theorem toNat_divStep_snd (r a d : UInt64) (hr : r.toNat < d.toNat) :
    (divStep r a d).2.toNat = (r.toNat * 2 ^ 64 + a.toNat) % d.toNat :=
  UInt64.toNat_sub_mul_divWide hr
namespace BigNat

/-! ## Digit model -/

/-- The value of digit `j` (`0` past the end, ignoring a byte past the last digit). -/
@[expose] public def digit (a : BigNat) (j : Nat) : Nat :=
  if j < a.n then (a.bytes.readU64 (j * 8)).toNat else 0

/-- The value of the low `k` digits. -/
@[expose] public def valUpTo (a : BigNat) : Nat → Nat
  | 0 => 0
  | k + 1 => a.valUpTo k + a.digit k * 2 ^ (64 * k)

/-- The value of a magnitude. -/
@[expose] public def val (a : BigNat) : Nat := a.valUpTo a.n

/-- No leading zero digit. -/
@[expose] public def IsNorm (a : BigNat) : Prop := a.n = 0 ∨ a.digit (a.n - 1) ≠ 0

public theorem digit_lt (a : BigNat) (j : Nat) : a.digit j < 2 ^ 64 := by
  unfold digit; split
  · exact (a.bytes.readU64 (j * 8)).toNat_lt
  · decide

public theorem get_toNat (a : BigNat) (i : USize) (h : i.toNat < a.n) : (a.get i h).toNat = a.digit i.toNat := by
  simp only [get, digit, ByteArray.ugetUInt64LE_eq, offset_toNat h, h, ↓reduceIte]

public theorem digit_set (a : BigNat) (i : USize) (h : i.toNat < a.n) (v : UInt64) (j : Nat) :
    (a.set i h v).digit j = if j = i.toNat then v.toNat else a.digit j := by
  have hn := n_set a i h v
  have ho := offset_toNat h
  by_cases hj : j = i.toNat
  · subst hj
    simp only [digit, hn, h, ↓reduceIte]
    simp only [set]
    rw [← ho, ByteArray.readU64_usetUInt64LE_self]
  · simp only [digit, hn, hj, ↓reduceIte]
    split
    · simp only [set]; rw [ByteArray.readU64_usetUInt64LE_of_disjoint _ _ _ _ _ (by rw [ho]; lia)]
    · rfl

public theorem getElem!_replicate (k : Nat) (x : Nat) : (ByteArray.replicate k 0)[x]! = 0 := by
  by_cases hx : x < (ByteArray.replicate k 0).size
  · rw [getElem!_pos (ByteArray.replicate k 0) x hx]
    simp [ByteArray.replicate, ByteArray.getElem_eq_getElem_data]
  · rw [getElem!_neg (ByteArray.replicate k 0) x hx]; rfl

public theorem digit_zeros (k : USize) (h) (j : Nat) : (zeros k h).digit j = 0 := by
  unfold digit; split
  · simp [bytes_zeros, ByteArray.readU64, getElem!_replicate]
  · rfl

public theorem valUpTo_congr {a b : BigNat} {k : Nat} (h : ∀ j, j < k → a.digit j = b.digit j) :
    a.valUpTo k = b.valUpTo k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [valUpTo, ih (fun j hj => h j (by lia)), h k (by lia)]

public theorem valUpTo_set_of_le (a : BigNat) (i : USize) (h) (v : UInt64) (k : Nat) (hk : k ≤ i.toNat) :
    (a.set i h v).valUpTo k = a.valUpTo k :=
  valUpTo_congr fun j hj => by rw [digit_set]; simp; lia

public theorem valUpTo_set_succ (a : BigNat) (i : USize) (h) (v : UInt64) :
    (a.set i h v).valUpTo (i.toNat + 1) = a.valUpTo i.toNat + v.toNat * 2 ^ (64 * i.toNat) := by
  rw [valUpTo, valUpTo_set_of_le _ _ _ _ _ (Nat.le_refl _), digit_set]; simp

public theorem digit_of_n_le (a : BigNat) (j : Nat) (hj : a.n ≤ j) : a.digit j = 0 := by
  have : ¬ j < a.n := by lia
  simp only [digit, this, ↓reduceIte]

public theorem valUpTo_of_n_le (a : BigNat) (k : Nat) (hk : a.n ≤ k) : a.valUpTo k = a.val := by
  induction k with
  | zero => simp [val, show a.n = 0 by lia, valUpTo]
  | succ k ih =>
    by_cases hk' : a.n ≤ k
    · rw [valUpTo, ih hk', digit_of_n_le _ _ hk']; simp
    · rw [show k + 1 = a.n by lia]; rfl

public theorem valUpTo_lt (a : BigNat) (k : Nat) : a.valUpTo k < 2 ^ (64 * k) := by
  induction k with
  | zero => simp [valUpTo]
  | succ k ih =>
    have := a.digit_lt k
    rw [valUpTo, show 64 * (k + 1) = 64 * k + 64 by lia, Nat.pow_add]
    generalize (2 : Nat) ^ (64 * k) = X at ih ⊢
    have : a.digit k * X ≤ (2 ^ 64 - 1) * X := Nat.mul_le_mul_right _ (by lia)
    grind

public theorem val_lt (a : BigNat) : a.val < 2 ^ (64 * a.n) := a.valUpTo_lt a.n

/-! ## `take` and `normalize` -/

public theorem getElem!_shrink (b : ByteArray) (m x : Nat) (hx : x < m) : (b.shrink m)[x]! = b[x]! := by
  by_cases h : x < b.size
  · rw [getElem!_pos (b.shrink m) x (by rw [size_shrink]; lia), getElem!_pos b x h]
    simp [ByteArray.shrink, ByteArray.getElem_extract]
  · rw [getElem!_neg (b.shrink m) x (by rw [size_shrink]; lia), getElem!_neg b x h]

public theorem digit_take (a : BigNat) (k : USize) (hk) (j : Nat) :
    (a.take k hk).digit j = if j < k.toNat then a.digit j else 0 := by
  split
  · next hj =>
    have h1 : j < (a.take k hk).n := by simp; lia
    have h2 : j < a.n := by lia
    simp only [digit, h1, h2, ↓reduceIte]
    simp only [take, ByteArray.readU64]
    simp (disch := lia) only [getElem!_shrink]
  · next hj => exact digit_of_n_le _ _ (by simp; lia)


public theorem topNonzero_spec (a : BigNat) (k : USize) (hk) :
    (∀ j, (a.topNonzero k hk).toNat ≤ j → j < k.toNat → a.digit j = 0) ∧
      ((a.topNonzero k hk).toNat = 0 ∨ a.digit ((a.topNonzero k hk).toNat - 1) ≠ 0) := by
  fun_induction topNonzero a k hk with
  | case1 k hk h hz ih =>
    rw [toNat_pred h] at ih
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨fun j hj1 hj2 => ?_, ih2⟩
    by_cases hj : j = k.toNat - 1
    · subst hj
      have := (get_toNat a (k - 1) (by rw [toNat_pred h]; lia)).trans
        (congrArg a.digit (toNat_pred h))
      rw [← this]; simp at hz; simp [hz]
    · exact ih1 j hj1 (by lia)
  | case2 k hk h hz =>
    refine ⟨fun j hj1 hj2 => by lia, Or.inr ?_⟩
    have := (get_toNat a (k - 1) (by rw [toNat_pred h]; lia)).trans
      (congrArg a.digit (toNat_pred h))
    rw [← this]; intro h0; apply hz; simpa [← UInt64.toNat_inj] using h0
  | case3 k hk h => exact ⟨fun j hj1 hj2 => by lia, Or.inl (by lia)⟩

public theorem valUpTo_eq_of_zero (a : BigNat) (m k : Nat) (hmk : m ≤ k)
    (hz : ∀ j, m ≤ j → j < k → a.digit j = 0) : a.valUpTo k = a.valUpTo m := by
  induction k with
  | zero => rw [show m = 0 by lia]
  | succ k ih =>
    by_cases h : m ≤ k
    · rw [valUpTo, hz k h (by lia), ih h (fun j h1 h2 => hz j h1 (by lia))]; simp
    · rw [show m = k + 1 by lia]

public theorem val_take (a : BigNat) (k : USize) (hk) : (a.take k hk).val = a.valUpTo k.toNat := by
  simp only [val, n_take]
  exact valUpTo_congr fun j hj => by rw [digit_take]; simp [hj]

public theorem val_normalize (a : BigNat) : a.normalize.val = a.val := by
  simp only [normalize]
  rw [val_take]
  obtain ⟨h1, -⟩ := a.topNonzero_spec a.usize a.usize_le
  rw [usize_toNat] at h1
  have := a.topNonzero_usize_le
  rw [val, valUpTo_eq_of_zero a _ a.n this h1]

public theorem isNorm_take (a : BigNat) (m : USize) (hm)
    (h2 : m.toNat = 0 ∨ a.digit (m.toNat - 1) ≠ 0) : (a.take m hm).IsNorm := by
  simp only [IsNorm, n_take]
  by_cases h0 : m.toNat = 0
  · exact Or.inl h0
  · refine Or.inr ?_
    rw [digit_take, ite_eq_left (by lia)]
    exact h2.resolve_left h0

public theorem isNorm_normalize (a : BigNat) : a.normalize.IsNorm :=
  isNorm_take _ _ _ (a.topNonzero_spec a.usize a.usize_le).2

end BigNat

open BigNat

/-! ## Addition -/

public theorem addTail_spec (a : BigNat) (la i : USize) (hla) (k : UInt64) (c : BigNat) (hc) (hi)
    (hk : k.toNat < 2) (S : Nat)
    (hinv : c.valUpTo i.toNat + k.toNat * 2 ^ (64 * i.toNat) = a.valUpTo i.toNat + S) :
    (addTail a la i hla k c hc hi).valUpTo (la.toNat + 1) = a.val + S ∧
      (addTail a la i hla k c hc hi).n = c.n := by
  fun_induction addTail a la i hla k c hc hi with
  | case1 i k c hc hi h hi' p ih =>
    have hd := a.digit_lt i.toNat
    have hlt := USize.lt_iff_toNat_lt.mp h
    have hg : (a.get i (by lia)).toNat = a.digit i.toNat := get_toNat _ _ _
    have hv : p.1.toNat = (a.digit i.toNat + k.toNat) % 2 ^ 64 := by
      simp only [p, toNat_addc_fst, hg, UInt64.toNat_zero, Nat.add_zero]
    have hcarry : p.2.toNat = (a.digit i.toNat + k.toNat) / 2 ^ 64 := by
      simp only [p, toNat_addc_snd, hg, UInt64.toNat_zero, Nat.add_zero]
    obtain ⟨ih1, ih2⟩ := ih (by rw [hcarry]; lia) (by
      rw [toNat_succ_of_lt h, valUpTo_set_succ, valUpTo, hv, hcarry,
        show 64 * (i.toNat + 1) = 64 * i.toNat + 64 by lia, Nat.pow_add]
      generalize (2 : Nat) ^ (64 * i.toNat) = X at hinv ⊢
      have hdm := Nat.div_add_mod (a.digit i.toNat + k.toNat) (2 ^ 64)
      grind)
    exact ⟨ih1, by simp⟩
  | case2 i k c hc hi h =>
    have hle := not_lt_toNat h
    have heq : i.toNat = la.toNat := by lia
    refine ⟨?_, by simp⟩
    rw [← heq, valUpTo_set_succ]
    rw [hinv, ← valUpTo_of_n_le a i.toNat (by lia)]

public theorem addLoop_spec (a b : BigNat) (la lb i : USize) (hla hlb hab) (k : UInt64) (c : BigNat) (hc) (hi)
    (hk : k.toNat < 2)
    (hinv : c.valUpTo i.toNat + k.toNat * 2 ^ (64 * i.toNat) = a.valUpTo i.toNat + b.valUpTo i.toNat) :
    (addLoop a b la lb i hla hlb hab k c hc hi).valUpTo (la.toNat + 1) = a.val + b.val ∧
      (addLoop a b la lb i hla hlb hab k c hc hi).n = c.n := by
  fun_induction addLoop a b la lb i hla hlb hab k c hc hi with
  | case1 i k c hc hi h hi' p ih =>
    have hlt := USize.lt_iff_toNat_lt.mp h
    have hga : (a.get i (by lia)).toNat = a.digit i.toNat := get_toNat _ _ _
    have hgb : (b.get i (by lia)).toNat = b.digit i.toNat := get_toNat _ _ _
    have hv : p.1.toNat = (a.digit i.toNat + b.digit i.toNat + k.toNat) % 2 ^ 64 := by
      simp only [p, toNat_addc_fst, hga, hgb]
    have hcarry : p.2.toNat = (a.digit i.toNat + b.digit i.toNat + k.toNat) / 2 ^ 64 := by
      simp only [p, toNat_addc_snd, hga, hgb]
    have hda := a.digit_lt i.toNat
    have hdb := b.digit_lt i.toNat
    obtain ⟨ih1, ih2⟩ := ih (by rw [hcarry]; lia) (by
      rw [toNat_succ_of_lt h, valUpTo_set_succ, valUpTo, valUpTo, hv, hcarry,
        show 64 * (i.toNat + 1) = 64 * i.toNat + 64 by lia, Nat.pow_add]
      generalize (2 : Nat) ^ (64 * i.toNat) = X at hinv ⊢
      have hdm := Nat.div_add_mod (a.digit i.toNat + b.digit i.toNat + k.toNat) (2 ^ 64)
      grind)
    exact ⟨ih1, by simp⟩
  | case2 i k c hc hi h =>
    have hle := not_lt_toNat h
    rw [valUpTo_of_n_le b i.toNat (by lia)] at hinv
    exact addTail_spec a la i hla k c hc _ hk b.val hinv

public theorem val_addCore (a b : BigNat) (hab h) : (addCore a b hab h).val = a.val + b.val := by
  obtain ⟨h1, h2⟩ := addLoop_spec a b a.usize b.usize 0 (usize_toNat a) (usize_toNat b) hab 0
    (zeros (a.usize + 1) (by rw [usize_succ_toNat]; exact h))
    (by rw [n_zeros, usize_succ_toNat]; lia) (by simp) (by simp) (by simp [valUpTo])
  simp only [usize_toNat] at h1
  simp only [addCore, val]
  rw [h2, n_zeros, usize_succ_toNat]
  exact h1

/-- `add` computes `a + b` unless it runs out of memory. -/
public theorem add_spec (a b : BigNat) (hok : (add a b).ok) :
    (add a b).get.val = a.val + b.val ∧ (add a b).get.IsNorm := by
  revert hok
  unfold add
  split <;> split <;> intro hok
  · exact ⟨by rw [Res.pure_get, val_normalize, val_addCore], isNorm_normalize _⟩
  · exact hok.elim
  · exact ⟨by rw [Res.pure_get, val_normalize, val_addCore, Nat.add_comm], isNorm_normalize _⟩
  · exact hok.elim

/-- `add` does not run out of memory if the sum fits into `maxBytes`. -/
public theorem add_ok (a b : BigNat) (h : (max a.n b.n + 1) * 8 ≤ maxBytes) : (add a b).ok := by
  unfold add
  split <;> split
  · trivial
  · lia
  · trivial
  · lia


/-! ## Comparison -/

public theorem BigNat.pow_le_val (a : BigNat) (ha : a.IsNorm) (hn : 0 < a.n) : 2 ^ (64 * (a.n - 1)) ≤ a.val := by
  have hd : a.digit (a.n - 1) ≠ 0 := ha.resolve_left (by lia)
  rw [BigNat.val, show a.n = (a.n - 1) + 1 by lia, BigNat.valUpTo]
  rw [show a.n - 1 + 1 - 1 = a.n - 1 by lia]
  have : 1 * 2 ^ (64 * (a.n - 1)) ≤ a.digit (a.n - 1) * 2 ^ (64 * (a.n - 1)) :=
    Nat.mul_le_mul_right _ (by lia)
  lia

public theorem compare_add_right' (x y c : Nat) : compare (x + c) (y + c) = compare x y := by
  rcases Nat.lt_trichotomy x y with h | h | h
  · rw [Nat.compare_eq_lt.mpr h, Nat.compare_eq_lt.mpr (by lia)]
  · subst h; rw [Nat.compare_eq_eq.mpr rfl, Nat.compare_eq_eq.mpr rfl]
  · rw [Nat.compare_eq_gt.mpr h, Nat.compare_eq_gt.mpr (by lia)]

public theorem cmpLoop_spec (a b : BigNat) (i : USize) (ha hb) :
    cmpLoop a b i ha hb = compare (a.valUpTo i.toNat) (b.valUpTo i.toNat) := by
  fun_induction cmpLoop a b i ha hb with
  | case1 i ha hb h x y hxy hlt =>
    have hx : x.toNat = a.digit (i.toNat - 1) :=
      (BigNat.get_toNat a (i - 1) _).trans (congrArg a.digit (toNat_pred h))
    have hy : y.toNat = b.digit (i.toNat - 1) :=
      (BigNat.get_toNat b (i - 1) _).trans (congrArg b.digit (toNat_pred h))
    have hlt' : x.toNat < y.toNat := hlt
    rw [show i.toNat = (i.toNat - 1) + 1 by lia, BigNat.valUpTo, BigNat.valUpTo]
    have la := a.valUpTo_lt (i.toNat - 1)
    have lb := b.valUpTo_lt (i.toNat - 1)
    rw [hx, hy] at hlt'
    generalize (2 : Nat) ^ (64 * (i.toNat - 1)) = X at la lb ⊢
    have : (a.digit (i.toNat - 1) + 1) * X ≤ b.digit (i.toNat - 1) * X :=
      Nat.mul_le_mul_right _ (by lia)
    rw [Nat.compare_eq_lt.mpr (by grind)]
  | case2 i ha hb h x y hxy hlt =>
    have hx : x.toNat = a.digit (i.toNat - 1) :=
      (BigNat.get_toNat a (i - 1) _).trans (congrArg a.digit (toNat_pred h))
    have hy : y.toNat = b.digit (i.toNat - 1) :=
      (BigNat.get_toNat b (i - 1) _).trans (congrArg b.digit (toNat_pred h))
    have hne : x.toNat ≠ y.toNat := by simpa [← UInt64.toNat_inj] using hxy
    have hlt' : y.toNat < x.toNat := by have : ¬ x.toNat < y.toNat := hlt; lia
    rw [show i.toNat = (i.toNat - 1) + 1 by lia, BigNat.valUpTo, BigNat.valUpTo]
    have la := a.valUpTo_lt (i.toNat - 1)
    have lb := b.valUpTo_lt (i.toNat - 1)
    rw [hx, hy] at hlt'
    generalize (2 : Nat) ^ (64 * (i.toNat - 1)) = X at la lb ⊢
    have : (b.digit (i.toNat - 1) + 1) * X ≤ a.digit (i.toNat - 1) * X :=
      Nat.mul_le_mul_right _ (by lia)
    rw [Nat.compare_eq_gt.mpr (by grind)]
  | case3 i ha hb h x y hxy ih =>
    have hx : x.toNat = a.digit (i.toNat - 1) :=
      (BigNat.get_toNat a (i - 1) _).trans (congrArg a.digit (toNat_pred h))
    have hy : y.toNat = b.digit (i.toNat - 1) :=
      (BigNat.get_toNat b (i - 1) _).trans (congrArg b.digit (toNat_pred h))
    have heq : x.toNat = y.toNat := by simp at hxy; simp [hxy]
    rw [ih, toNat_pred h]
    conv => rhs; rw [show i.toNat = (i.toNat - 1) + 1 by lia, BigNat.valUpTo, BigNat.valUpTo]
    rw [← hx, ← hy, heq]
    exact (compare_add_right' _ _ _).symm
  | case4 i ha hb h => simp [show i.toNat = 0 by lia, BigNat.valUpTo]

public theorem cmp_spec (a b : BigNat) (ha : a.IsNorm) (hb : b.IsNorm) : cmp a b = compare a.val b.val := by
  unfold cmp
  dsimp only
  split
  · next h =>
    rw [cmpLoop_spec, BigNat.usize_toNat]
    have : a.n = b.n := by
      have := congrArg USize.toNat h; simp only [BigNat.usize_toNat] at this; exact this
    rw [BigNat.valUpTo_of_n_le a _ (by lia), BigNat.valUpTo_of_n_le b _ (by lia)]
  · next h =>
    have hne : a.n ≠ b.n := fun h' => h (USize.toNat_inj.mp (by simp only [BigNat.usize_toNat, h']))
    split
    · next hlt =>
      have : a.n < b.n := by
        have := USize.lt_iff_toNat_lt.mp hlt; simpa only [BigNat.usize_toNat] using this
      have h1 := a.val_lt
      have h2 := b.pow_le_val hb (by lia)
      have : 2 ^ (64 * a.n) ≤ 2 ^ (64 * (b.n - 1)) := Nat.pow_le_pow_right (by lia) (by lia)
      rw [Nat.compare_eq_lt.mpr (by lia)]
    · next hlt =>
      have : b.n < a.n := by
        have := not_lt_toNat hlt; simp only [BigNat.usize_toNat] at this; lia
      have h1 := b.val_lt
      have h2 := a.pow_le_val ha (by lia)
      have : 2 ^ (64 * b.n) ≤ 2 ^ (64 * (a.n - 1)) := Nat.pow_le_pow_right (by lia) (by lia)
      rw [Nat.compare_eq_gt.mpr (by lia)]


/-! ## Subtraction -/

public theorem subTail_spec (a : BigNat) (la i : USize) (hla) (k : UInt64) (c : BigNat) (hc) (hi)
    (hk : k.toNat < 2) (S : Nat)
    (hinv : a.valUpTo i.toNat + k.toNat * 2 ^ (64 * i.toNat) = S + c.valUpTo i.toNat) :
    ∃ k' : Nat, k' < 2 ∧
      a.val + k' * 2 ^ (64 * la.toNat) = S + (subTail a la i hla k c hc hi).valUpTo la.toNat ∧
      (subTail a la i hla k c hc hi).n = c.n := by
  fun_induction subTail a la i hla k c hc hi with
  | case1 i k c hc hi h hi' p ih =>
    have hlt := USize.lt_iff_toNat_lt.mp h
    have hg : (a.get i (by lia)).toNat = a.digit i.toNat := BigNat.get_toNat _ _ _
    obtain ⟨hs1, hs2⟩ := subb_spec (a.get i (by lia)) 0 k hk
    have hp : subb (a.get i (by lia)) 0 k = p := rfl
    rw [hp] at hs1 hs2
    simp only [UInt64.toNat_zero, Nat.zero_add, hg] at hs1
    obtain ⟨k', hk', h1, h2⟩ := ih hs2 (by
      rw [toNat_succ_of_lt h, BigNat.valUpTo_set_succ, BigNat.valUpTo,
        show 64 * (i.toNat + 1) = 64 * i.toNat + 64 by lia, Nat.pow_add]
      generalize (2 : Nat) ^ (64 * i.toNat) = X at hinv ⊢
      grind)
    exact ⟨k', hk', h1, by simpa using h2⟩
  | case2 i k c hc hi h =>
    have hle := not_lt_toNat h
    have heq : i.toNat = la.toNat := by lia
    refine ⟨k.toNat, hk, ?_, rfl⟩
    rw [← heq, ← BigNat.valUpTo_of_n_le a i.toNat (by lia)]
    exact hinv

public theorem subLoop_spec (a b : BigNat) (la lb i : USize) (hla hlb hab) (k : UInt64) (c : BigNat) (hc) (hi)
    (hk : k.toNat < 2)
    (hinv : a.valUpTo i.toNat + k.toNat * 2 ^ (64 * i.toNat) = b.valUpTo i.toNat + c.valUpTo i.toNat) :
    ∃ k' : Nat, k' < 2 ∧
      a.val + k' * 2 ^ (64 * la.toNat) =
        b.val + (subLoop a b la lb i hla hlb hab k c hc hi).valUpTo la.toNat ∧
      (subLoop a b la lb i hla hlb hab k c hc hi).n = c.n := by
  fun_induction subLoop a b la lb i hla hlb hab k c hc hi with
  | case1 i k c hc hi h hi' p ih =>
    have hlt := USize.lt_iff_toNat_lt.mp h
    have hga : (a.get i (by lia)).toNat = a.digit i.toNat := BigNat.get_toNat _ _ _
    have hgb : (b.get i (by lia)).toNat = b.digit i.toNat := BigNat.get_toNat _ _ _
    obtain ⟨hs1, hs2⟩ := subb_spec (a.get i (by lia)) (b.get i (by lia)) k hk
    have hp : subb (a.get i (by lia)) (b.get i (by lia)) k = p := rfl
    rw [hp] at hs1 hs2
    simp only [hga, hgb] at hs1
    obtain ⟨k', hk', h1, h2⟩ := ih hs2 (by
      rw [toNat_succ_of_lt h, BigNat.valUpTo_set_succ, BigNat.valUpTo, BigNat.valUpTo,
        show 64 * (i.toNat + 1) = 64 * i.toNat + 64 by lia, Nat.pow_add]
      generalize (2 : Nat) ^ (64 * i.toNat) = X at hinv ⊢
      grind)
    exact ⟨k', hk', h1, by simpa using h2⟩
  | case2 i k c hc hi h =>
    have hle := not_lt_toNat h
    rw [BigNat.valUpTo_of_n_le b i.toNat (by lia)] at hinv
    exact subTail_spec a la i hla k c hc _ hk b.val hinv

public theorem BigNat.n_subCore (a b : BigNat) (hab) : (subCore a b hab).n = a.n := by
  obtain ⟨_, _, _, h2⟩ := subLoop_spec a b a.usize b.usize 0 (BigNat.usize_toNat a)
    (BigNat.usize_toNat b) hab 0 (BigNat.zeros a.usize (by rw [BigNat.usize_toNat]; exact a.n_le))
    (by rw [BigNat.n_zeros, BigNat.usize_toNat]; lia) (by simp) (by simp) (by simp [BigNat.valUpTo])
  show (subLoop _ _ _ _ _ _ _ _ _ _ _ _).n = a.n
  simp only [h2, BigNat.n_zeros, BigNat.usize_toNat]

public theorem val_subCore (a b : BigNat) (hab) (hle : b.val ≤ a.val) :
    (subCore a b hab).val = a.val - b.val := by
  obtain ⟨k', hk', h1, -⟩ := subLoop_spec a b a.usize b.usize 0 (BigNat.usize_toNat a)
    (BigNat.usize_toNat b) hab 0 (BigNat.zeros a.usize (by rw [BigNat.usize_toNat]; exact a.n_le))
    (by rw [BigNat.n_zeros, BigNat.usize_toNat]; lia) (by simp) (by simp) (by simp [BigNat.valUpTo])
  simp only [BigNat.usize_toNat] at h1
  change a.val + k' * _ = b.val + (subCore a b hab).valUpTo a.n at h1
  have hval : (subCore a b hab).val = (subCore a b hab).valUpTo a.n := by
    rw [BigNat.val, BigNat.n_subCore]
  have := (subCore a b hab).valUpTo_lt a.n
  have := a.val_lt
  -- a borrow out of the top digit would make the result exceed `2^(64 n)`
  rcases (by lia : k' = 0 ∨ k' = 1) with h | h <;> subst h <;> lia

@[simp] public theorem BigNat.n_empty : BigNat.empty.n = 0 := by
  simp [BigNat.empty, BigNat.n, BigNat.size_replicate]
@[simp] public theorem BigNat.val_empty : BigNat.empty.val = 0 := by rw [BigNat.val, BigNat.n_empty]; rfl
public theorem BigNat.isNorm_empty : BigNat.empty.IsNorm := Or.inl BigNat.n_empty

public theorem BigNat.n_le_of_val_le (a b : BigNat) (hb : b.IsNorm) (hle : b.val ≤ a.val) : b.n ≤ a.n := by
  rcases Nat.eq_zero_or_pos b.n with h | h
  · lia
  · have h1 := b.pow_le_val hb h
    have h2 := a.val_lt
    have : 2 ^ (64 * (b.n - 1)) < 2 ^ (64 * a.n) := by lia
    have := (Nat.pow_lt_pow_iff_right (by lia)).mp this
    lia

/-- `sub` computes truncated subtraction of normalized magnitudes. -/
public theorem sub_spec (a b : BigNat) (ha : a.IsNorm) (hb : b.IsNorm) :
    (sub a b).val = a.val - b.val ∧ (sub a b).IsNorm := by
  unfold sub
  rw [cmp_spec a b ha hb]
  split
  · next h =>
    have : a.val < b.val := by simpa [Nat.compare_eq_lt] using h
    exact ⟨by rw [BigNat.val_empty]; lia, BigNat.isNorm_empty⟩
  · next h =>
    have hle : b.val ≤ a.val := by
      have : ¬ compare a.val b.val = .lt := by simpa using h
      rw [Nat.compare_eq_lt] at this; lia
    split
    · exact ⟨by rw [BigNat.val_normalize, val_subCore _ _ _ hle], BigNat.isNorm_normalize _⟩
    · next hn => exact absurd (BigNat.n_le_of_val_le a b hb hle) hn


/-! ## Writing digits -/

public theorem BigNat.valUpTo_set (c : BigNat) (p : USize) (h) (v : UInt64) (T : Nat) (hp : p.toNat < T) :
    (c.set p h v).valUpTo T + c.digit p.toNat * 2 ^ (64 * p.toNat) =
      c.valUpTo T + v.toNat * 2 ^ (64 * p.toNat) := by
  induction T with
  | zero => lia
  | succ T ih =>
    rw [BigNat.valUpTo, BigNat.valUpTo, BigNat.digit_set]
    by_cases hT : p.toNat < T
    · rw [ite_eq_right (by lia)]; have := ih hT; lia
    · have : p.toNat = T := by lia
      subst this
      rw [ite_eq_left rfl, BigNat.valUpTo_set_of_le _ _ _ _ _ (Nat.le_refl _)]
      lia

public theorem BigNat.valUpTo_set' (c : BigNat) (p : USize) (h) (v : UInt64) (T q : Nat) (hq : p.toNat = q)
    (hp : q < T) :
    (c.set p h v).valUpTo T + c.digit q * 2 ^ (64 * q) = c.valUpTo T + v.toNat * 2 ^ (64 * q) := by
  subst hq; exact c.valUpTo_set p h v T hp

public theorem BigNat.valUpTo_zeros (k : USize) (h) (T : Nat) : (BigNat.zeros k h).valUpTo T = 0 := by
  induction T with
  | zero => rfl
  | succ T ih => rw [BigNat.valUpTo, ih, BigNat.digit_zeros]; simp


/-! ## Shifts -/

public theorem shl_step (x p s : UInt64) (hs0 : 0 < s.toNat) (hs1 : s.toNat < 64) :
    ((x <<< s) ||| (p >>> (64 - s))).toNat + (x >>> (64 - s)).toNat * 2 ^ 64 =
      x.toNat * 2 ^ s.toNat + (p >>> (64 - s)).toNat := by
  have hsub : (64 - s).toNat = 64 - s.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; lia))]; simp
  have hp := p.toNat_lt
  have hEF : 2 ^ (64 - s.toNat) * 2 ^ s.toNat = 2 ^ 64 := by
    rw [← Nat.pow_add, show 64 - s.toNat + s.toNat = 64 by lia]
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, hsub,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, show s.toNat % 64 = s.toNat by lia,
    show (64 - s.toNat) % 64 = 64 - s.toNat by lia]
  have hq : p.toNat / 2 ^ (64 - s.toNat) < 2 ^ s.toNat := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, hEF]; exact hp
  rw [← hEF, Nat.mul_mod_mul_right, ByteArray.or_shift_eq_add _ _ _ hq]
  have hX := Nat.div_add_mod x.toNat (2 ^ (64 - s.toNat))
  generalize 2 ^ (64 - s.toNat) = F at *
  generalize 2 ^ s.toNat = E at *
  generalize p.toNat / F = q at *
  generalize x.toNat = X at *
  rw [← hX]
  grind

public theorem BigNat.valUpTo_set_succ' (c : BigNat) (p : USize) (h) (v : UInt64) (q : Nat) (hq : p.toNat = q) :
    (c.set p h v).valUpTo (q + 1) = c.valUpTo q + v.toNat * 2 ^ (64 * q) := by
  subst hq; exact c.valUpTo_set_succ p h v

public theorem copyLoop_spec (a : BigNat) (la q i : USize) (hla) (c : BigNat) (hc) (hi)
    (hz : ∀ p, q.toNat + i.toNat ≤ p → c.digit p = 0)
    (hinv : c.valUpTo (q.toNat + i.toNat) = a.valUpTo i.toNat * 2 ^ (64 * q.toNat)) :
    (copyLoop a la q i hla c hc hi).valUpTo (q.toNat + la.toNat) = a.val * 2 ^ (64 * q.toNat) ∧
      (∀ p, q.toNat + la.toNat ≤ p → (copyLoop a la q i hla c hc hi).digit p = 0) ∧
      (copyLoop a la q i hla c hc hi).n = c.n := by
  fun_induction copyLoop a la q i hla c hc hi with
  | case1 i c hc hi h hi' hqi ih =>
    have hsucc := toNat_succ_of_lt h
    have hg : (a.get i (by lia)).toNat = a.digit i.toNat := BigNat.get_toNat _ _ _
    obtain ⟨h1, h2, h3⟩ := ih (fun p hp => by
        rw [BigNat.digit_set, ite_eq_right (by rw [hqi]; lia), hz p (by lia)]) (by
      rw [hsucc, show q.toNat + (i.toNat + 1) = (q.toNat + i.toNat) + 1 by lia,
        BigNat.valUpTo_set_succ' _ _ _ _ _ hqi, hg, hinv, BigNat.valUpTo,
        show 64 * (q.toNat + i.toNat) = 64 * q.toNat + 64 * i.toNat by lia, Nat.pow_add]
      generalize (2 : Nat) ^ (64 * q.toNat) = Y
      generalize (2 : Nat) ^ (64 * i.toNat) = Z
      grind)
    exact ⟨h1, h2, by simp⟩
  | case2 i c hc hi h =>
    have hle := not_lt_toNat h
    have hil : i.toNat = la.toNat := by lia
    rw [hil] at hz hinv
    exact ⟨by rw [hinv, BigNat.valUpTo_of_n_le a la.toNat (by lia)], hz, rfl⟩

public theorem shlLoop_spec (a : BigNat) (la q : USize) (s : UInt64) (hs0 : 0 < s.toNat) (hs1 : s.toNat < 64)
    (i : USize) (hla) (prev : UInt64) (c : BigNat) (hc) (hi)
    (hz : ∀ p, q.toNat + i.toNat ≤ p → c.digit p = 0)
    (hinv : c.valUpTo (q.toNat + i.toNat) + (prev >>> (64 - s)).toNat * 2 ^ (64 * (q.toNat + i.toNat)) =
      a.valUpTo i.toNat * 2 ^ s.toNat * 2 ^ (64 * q.toNat)) :
    (shlLoop a la q s i hla prev c hc hi).valUpTo (q.toNat + la.toNat + 1) =
        a.val * 2 ^ s.toNat * 2 ^ (64 * q.toNat) ∧
      (∀ p, q.toNat + la.toNat + 1 ≤ p → (shlLoop a la q s i hla prev c hc hi).digit p = 0) ∧
      (shlLoop a la q s i hla prev c hc hi).n = c.n := by
  fun_induction shlLoop a la q s i hla prev c hc hi with
  | case1 i prev c hc hi h hi' hqi x ih =>
    have hsucc := toNat_succ_of_lt h
    have hg : x.toNat = a.digit i.toNat := BigNat.get_toNat _ _ _
    have hstep := shl_step x prev s hs0 hs1
    obtain ⟨h1, h2, h3⟩ := ih (fun p hp => by
        rw [BigNat.digit_set, ite_eq_right (by rw [hqi]; lia), hz p (by lia)]) (by
      rw [hg] at hstep
      rw [hsucc, show q.toNat + (i.toNat + 1) = (q.toNat + i.toNat) + 1 by lia,
        BigNat.valUpTo_set_succ' _ _ _ _ _ hqi, BigNat.valUpTo,
        show 64 * (q.toNat + i.toNat + 1) = 64 * q.toNat + 64 * i.toNat + 64 by lia,
        show 64 * (q.toNat + i.toNat) = 64 * q.toNat + 64 * i.toNat by lia]
      simp only [Nat.pow_add]
      rw [show 64 * (q.toNat + i.toNat) = 64 * q.toNat + 64 * i.toNat by lia, Nat.pow_add] at hinv
      generalize (2 : Nat) ^ (64 * q.toNat) = Y at hinv ⊢
      generalize (2 : Nat) ^ (64 * i.toNat) = Z at hinv ⊢
      generalize (2 : Nat) ^ s.toNat = E at hinv hstep ⊢
      generalize (x <<< s ||| prev >>> (64 - s)).toNat = d at hstep ⊢
      generalize (x >>> (64 - s)).toNat = c' at hstep ⊢
      generalize (prev >>> (64 - s)).toNat = cr at hstep hinv ⊢
      have h1 := congrArg (· * (Y * Z)) hstep
      simp only [Nat.add_mul] at h1
      grind)
    exact ⟨h1, h2, by simp⟩
  | case2 i prev c hc hi h hql =>
    have hle := not_lt_toNat h
    have hil : i.toNat = la.toNat := by lia
    rw [hil] at hz hinv
    refine ⟨?_, fun p hp => by rw [BigNat.digit_set, ite_eq_right (by rw [hql]; lia), hz p (by lia)],
      by simp⟩
    rw [BigNat.valUpTo_set_succ' _ _ _ _ _ hql, hinv, BigNat.valUpTo_of_n_le a la.toNat (by lia)]

public theorem copyLoop_val (a : BigNat) (q : USize) (c : BigNat) (hc hi) (hcz : ∀ p, c.digit p = 0)
    (hn : c.n = a.n + q.toNat + 1) :
    (copyLoop a a.usize q 0 (BigNat.usize_toNat a) c hc hi).val = a.val * 2 ^ (64 * q.toNat) := by
  obtain ⟨h1, h2, h3⟩ := copyLoop_spec a a.usize q 0 (BigNat.usize_toNat a) c hc hi
    (fun p _ => hcz p) (by
      rw [show (0 : USize).toNat = 0 from rfl, Nat.add_zero,
        BigNat.valUpTo_eq_of_zero c 0 q.toNat (by lia) (fun p _ _ => hcz p)]; simp [BigNat.valUpTo])
  rw [BigNat.usize_toNat] at h1 h2
  rw [BigNat.val, h3, hn, BigNat.valUpTo_eq_of_zero _ (q.toNat + a.n) _ (by lia)
    (fun p hp _ => h2 p hp)]
  exact h1

public theorem shlLoop_val (a : BigNat) (q : USize) (s : UInt64) (hs0 : 0 < s.toNat) (hs1 : s.toNat < 64)
    (c : BigNat) (hc hi) (hcz : ∀ p, c.digit p = 0) (hn : c.n = a.n + q.toNat + 1) :
    (shlLoop a a.usize q s 0 (BigNat.usize_toNat a) 0 c hc hi).val =
      a.val * 2 ^ s.toNat * 2 ^ (64 * q.toNat) := by
  obtain ⟨h1, -, h3⟩ := shlLoop_spec a a.usize q s hs0 hs1 0 (BigNat.usize_toNat a) 0 c hc hi
    (fun p _ => hcz p) (by
      rw [show (0 : USize).toNat = 0 from rfl, Nat.add_zero,
        BigNat.valUpTo_eq_of_zero c 0 q.toNat (by lia) (fun p _ _ => hcz p)]; simp [BigNat.valUpTo])
  rw [BigNat.usize_toNat] at h1
  rw [BigNat.val, h3, hn, show a.n + q.toNat + 1 = q.toNat + a.n + 1 by lia]
  exact h1

public theorem shiftBuf_toNat (a : BigNat) (q : USize) (h : (a.n + q.toNat + 1) * 8 ≤ maxBytes) :
    (a.usize + q + 1).toNat = a.n + q.toNat + 1 := by
  have := maxBytes_lt
  have h1 : (a.usize + q).toNat = a.n + q.toNat := by
    rw [toNat_add_of_lt_size (by rw [BigNat.usize_toNat]; lia), BigNat.usize_toNat]
  rw [toNat_succ_of_lt_size (by rw [h1]; lia), h1]

public theorem shiftRight5_toNat (sh : USize) : (sh >>> 6).toNat = sh.toNat / 64 := by
  have : (6 : USize).toNat % System.Platform.numBits = 6 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  rw [USize.toNat_shiftRight, this, Nat.shiftRight_eq_div_pow]

public theorem and31_toNat (sh : USize) : (sh &&& 63).toUInt64.toNat = sh.toNat % 64 := by
  have h1 : (sh &&& 63).toNat = sh.toNat % 64 := by
    rw [USize.toNat_and, show (63 : USize).toNat = 2 ^ 6 - 1 by
      rcases System.Platform.numBits_eq with h | h <;> simp [USize.toNat_ofNat, h],
      Nat.and_two_pow_sub_one_eq_mod]
  simp only [USize.toNat_toUInt64, h1]

/-- `shiftLeft` does not run out of memory if the result fits into `maxBytes`. -/
public theorem shiftLeft_ok (a : BigNat) (sh : USize)
    (h : (a.n + sh.toNat / 64 + 1) * 8 ≤ maxBytes) : (shiftLeft a sh).ok := by
  unfold shiftLeft
  dsimp only
  rw [dite_eq_left (by rw [shiftRight5_toNat]; exact h)]
  trivial

/-- `shiftLeft` multiplies by `2^sh` unless it runs out of memory. -/
public theorem val_shiftLeft (a : BigNat) (sh : USize) (hok : (shiftLeft a sh).ok) :
    (shiftLeft a sh).get.val = a.val * 2 ^ sh.toNat ∧ (shiftLeft a sh).get.IsNorm := by
  revert hok
  unfold shiftLeft
  dsimp only
  split
  case isFalse => exact False.elim
  rename_i h
  intro _
  rw [shiftRight5_toNat] at h
  rw [Res.pure_get]
  refine ⟨?_, BigNat.isNorm_normalize _⟩
  rw [BigNat.val_normalize]
  have hq := shiftRight5_toNat sh
  have hs := and31_toNat sh
  have hsh : 2 ^ sh.toNat = 2 ^ (sh &&& 63).toUInt64.toNat * 2 ^ (64 * (sh >>> 6).toNat) := by
    rw [← Nat.pow_add, hq, hs]; congr 1; lia
  rw [hsh]
  split
  · next h0 =>
    have hs0 : (sh &&& 63).toUInt64.toNat = 0 := by simpa [← UInt64.toNat_inj] using h0
    rw [hs0, Nat.pow_zero, Nat.one_mul]
    apply copyLoop_val _ _ _ _ _ (fun p => BigNat.digit_zeros _ _ _)
    rw [BigNat.n_zeros, shiftBuf_toNat a _ (by rw [hq]; exact h)]
  · next h0 =>
    have hs0 : 0 < (sh &&& 63).toUInt64.toNat := by
      have : (sh &&& 63).toUInt64.toNat ≠ 0 := fun h' => h0 (by simpa [← UInt64.toNat_inj] using h')
      lia
    rw [← Nat.mul_assoc]
    apply shlLoop_val _ _ _ hs0 (by rw [hs]; lia) _ _ _ (fun p => BigNat.digit_zeros _ _ _)
    rw [BigNat.n_zeros, shiftBuf_toNat a _ (by rw [hq]; exact h)]


public theorem shr_step (x y s : UInt64) (hs0 : 0 < s.toNat) (hs1 : s.toNat < 64) :
    ((x >>> s) ||| (y <<< (64 - s))).toNat * 2 ^ s.toNat + x.toNat % 2 ^ s.toNat =
      x.toNat + y.toNat % 2 ^ s.toNat * 2 ^ 64 := by
  have hsub : (64 - s).toNat = 64 - s.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; lia))]; simp
  have hx := x.toNat_lt
  have hEF : 2 ^ s.toNat * 2 ^ (64 - s.toNat) = 2 ^ 64 := by
    rw [← Nat.pow_add, show s.toNat + (64 - s.toNat) = 64 by lia]
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, hsub,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, show s.toNat % 64 = s.toNat by lia,
    show (64 - s.toNat) % 64 = 64 - s.toNat by lia]
  have hq : x.toNat / 2 ^ s.toNat < 2 ^ (64 - s.toNat) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, hEF]; exact hx
  rw [← hEF, Nat.mul_mod_mul_right, Nat.or_comm, ByteArray.or_shift_eq_add _ _ _ hq]
  have hX := Nat.div_add_mod x.toNat (2 ^ s.toNat)
  generalize 2 ^ (64 - s.toNat) = F at *
  generalize 2 ^ s.toNat = E at *
  generalize x.toNat / E = q at *
  generalize y.toNat % E = r at *
  generalize x.toNat = X at *
  rw [← hX]
  grind

/-- The value of the `i` digits starting at digit `q`. -/
@[expose] public def BigNat.valFrom (a : BigNat) (q : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => a.valFrom q i + a.digit (q + i) * 2 ^ (64 * i)

public theorem BigNat.valUpTo_add (a : BigNat) (q i : Nat) :
    a.valUpTo (q + i) = a.valUpTo q + 2 ^ (64 * q) * a.valFrom q i := by
  induction i with
  | zero => simp [BigNat.valFrom]
  | succ i ih =>
    rw [show q + (i + 1) = (q + i) + 1 by lia, BigNat.valUpTo, ih, BigNat.valFrom,
      show 64 * (q + i) = 64 * q + 64 * i by lia, Nat.pow_add]
    generalize (2 : Nat) ^ (64 * q) = Y; generalize (2 : Nat) ^ (64 * i) = Z
    grind

public theorem copyDown_spec (a : BigNat) (q n : USize) (hqn) (i : USize) (c : BigNat) (hc) (hi)
    (hinv : c.valUpTo i.toNat = a.valFrom q.toNat i.toNat) :
    (copyDown a q n hqn i c hc hi).valUpTo n.toNat = a.valFrom q.toNat n.toNat ∧
      (copyDown a q n hqn i c hc hi).n = c.n := by
  fun_induction copyDown a q n hqn i c hc hi with
  | case1 i c hc hi h hi' hqi ih =>
    have hsucc := toNat_succ_of_lt h
    have hg : (a.get (q + i) (by lia)).toNat = a.digit (q.toNat + i.toNat) := by
      rw [BigNat.get_toNat, hqi]
    obtain ⟨h1, h2⟩ := ih (by
      rw [hsucc, BigNat.valUpTo_set_succ, hinv, BigNat.valFrom, hg])
    exact ⟨h1, by simpa using h2⟩
  | case2 i c hc hi h =>
    have hle := not_lt_toNat h
    rw [show i.toNat = n.toNat by lia] at hinv
    exact ⟨hinv, rfl⟩

public theorem shrLoop_spec (a : BigNat) (q n : USize) (s : UInt64) (hs0 : 0 < s.toNat) (hs1 : s.toNat < 64)
    (hqn) (i : USize) (c : BigNat) (hc) (hi)
    (hinv : c.valUpTo i.toNat * 2 ^ s.toNat + a.digit q.toNat % 2 ^ s.toNat =
      a.valFrom q.toNat i.toNat + a.digit (q.toNat + i.toNat) % 2 ^ s.toNat * 2 ^ (64 * i.toNat)) :
    (shrLoop a q n s hqn i c hc hi).valUpTo n.toNat * 2 ^ s.toNat + a.digit q.toNat % 2 ^ s.toNat =
        a.valFrom q.toNat n.toNat ∧
      (shrLoop a q n s hqn i c hc hi).n = c.n := by
  fun_induction shrLoop a q n s hqn i c hc hi with
  | case1 i c hc hi h hi' hqi x y ih =>
    have hsucc := toNat_succ_of_lt h
    have hx : x.toNat = a.digit (q.toNat + i.toNat) := by
      simp only [x]; rw [BigNat.get_toNat, hqi]
    have hy : y.toNat = a.digit (q.toNat + i.toNat + 1) := by
      simp only [y]; split
      · next h2 =>
        rw [BigNat.get_toNat]
        congr 1
        rw [toNat_succ_of_lt_size (by have := a.n_lt_size; lia), hqi]
      · next h2 =>
        have : n.toNat ≤ i.toNat + 1 := by
          have := not_lt_toNat h2; rw [toNat_succ_of_lt h] at this; lia
        rw [BigNat.digit_of_n_le _ _ (by lia)]; rfl
    have hstep := shr_step x y s hs0 hs1
    rw [hx, hy] at hstep
    obtain ⟨h1, h2⟩ := ih (by
      rw [hsucc, BigNat.valUpTo_set_succ, BigNat.valFrom, show q.toNat + (i.toNat + 1) = q.toNat + i.toNat + 1
        by lia, show 64 * (i.toNat + 1) = 64 * i.toNat + 64 by lia, Nat.pow_add]
      generalize (2 : Nat) ^ (64 * i.toNat) = Z at hinv ⊢
      generalize (2 : Nat) ^ s.toNat = E at hinv hstep ⊢
      generalize ((x >>> s) ||| (y <<< (64 - s))).toNat = d at hstep ⊢
      have h1 := congrArg (· * Z) hstep
      simp only [Nat.add_mul] at h1
      grind)
    exact ⟨h1, by simp⟩
  | case2 i c hc hi h =>
    have hle := not_lt_toNat h
    rw [show i.toNat = n.toNat by lia, BigNat.digit_of_n_le a (q.toNat + n.toNat) (by lia)] at hinv
    exact ⟨by rw [hinv]; simp, rfl⟩


public theorem copyDown_val (a : BigNat) (q n : USize) (hqn) (c : BigNat) (hc hi) (hn : c.n = n.toNat) :
    (copyDown a q n hqn 0 c hc hi).val = a.valFrom q.toNat n.toNat := by
  obtain ⟨h1, h2⟩ := copyDown_spec a q n hqn 0 c hc hi (by
    show c.valUpTo 0 = a.valFrom q.toNat 0; rfl)
  rw [BigNat.val, h2, hn]; exact h1

public theorem shrLoop_val (a : BigNat) (q n : USize) (s : UInt64) (hs0 : 0 < s.toNat) (hs1 : s.toNat < 64)
    (hqn) (c : BigNat) (hc hi) (hn : c.n = n.toNat) :
    (shrLoop a q n s hqn 0 c hc hi).val * 2 ^ s.toNat + a.digit q.toNat % 2 ^ s.toNat =
      a.valFrom q.toNat n.toNat := by
  obtain ⟨h1, h2⟩ := shrLoop_spec a q n s hs0 hs1 hqn 0 c hc hi (by
    show c.valUpTo 0 * _ + _ = a.valFrom q.toNat 0 + a.digit (q.toNat + 0) % _ * 2 ^ (64 * 0)
    simp [BigNat.valUpTo, BigNat.valFrom])
  rw [BigNat.val, h2, hn]; exact h1

public theorem BigNat.val_split (a : BigNat) (q n : Nat) (hqn : q + n = a.n) :
    a.val = a.valUpTo q + 2 ^ (64 * q) * a.valFrom q n := by
  rw [BigNat.val, ← hqn, BigNat.valUpTo_add]

public theorem div_pow_split (lo hi Y : Nat) (hlo : lo < Y) : (lo + Y * hi) / Y = hi := by
  rw [Nat.add_comm, Nat.mul_add_div (by lia), Nat.div_eq_of_lt hlo, Nat.add_zero]

public theorem shrLoop_val' (a : BigNat) (q n : USize) (s : UInt64) (hs0 : 0 < s.toNat) (hs1 : s.toNat < 64)
    (hqn) (c : BigNat) (hc hi) (hn : c.n = n.toNat) :
    (shrLoop a q n s hqn 0 c hc hi).val = a.valFrom q.toNat n.toNat / 2 ^ s.toNat := by
  rw [← shrLoop_val a q n s hs0 hs1 hqn c hc hi hn, Nat.add_comm, Nat.mul_comm,
    div_pow_split _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos _))]

/-- `shiftRight` divides by `2^sh`. -/
public theorem val_shiftRight (a : BigNat) (sh : USize) :
    (shiftRight a sh).val = a.val / 2 ^ sh.toNat ∧ (shiftRight a sh).IsNorm := by
  have hq := shiftRight5_toNat sh
  have hs := and31_toNat sh
  have hsh : 2 ^ sh.toNat = 2 ^ (64 * (sh >>> 6).toNat) * 2 ^ (sh &&& 63).toUInt64.toNat := by
    rw [← Nat.pow_add, hq, hs]; congr 1; lia
  unfold shiftRight
  dsimp only
  split
  · next h =>
    refine ⟨?_, BigNat.isNorm_normalize _⟩
    rw [BigNat.val_normalize, hsh, ← Nat.div_div_eq_div_mul]
    have hn : (a.usize - sh >>> 6).toNat = a.n - (sh >>> 6).toNat := by
      rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by rw [BigNat.usize_toNat]; lia)),
        BigNat.usize_toNat]
    have hsplit := a.val_split (sh >>> 6).toNat (a.usize - sh >>> 6).toNat (by rw [hn]; lia)
    have hlo := a.valUpTo_lt (sh >>> 6).toNat
    rw [hsplit, show 64 * (sh >>> 6).toNat = 64 * (sh >>> 6).toNat from rfl,
      div_pow_split _ _ _ hlo]
    split
    · next h0 =>
      have hs0 : (sh &&& 63).toUInt64.toNat = 0 := by simpa [← UInt64.toNat_inj] using h0
      rw [hs0, Nat.pow_zero, Nat.div_one]
      exact copyDown_val _ _ _ _ _ _ _ (by rw [BigNat.n_zeros])
    · next h0 =>
      have hs0 : 0 < (sh &&& 63).toUInt64.toNat := by
        have : (sh &&& 63).toUInt64.toNat ≠ 0 := fun h' => h0 (by simpa [← UInt64.toNat_inj] using h')
        lia
      exact shrLoop_val' a _ _ _ hs0 (by rw [hs]; lia) _ _ _ _ (by rw [BigNat.n_zeros])
  · next h =>
    refine ⟨?_, BigNat.isNorm_empty⟩
    rw [BigNat.val_empty, eq_comm, Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)]
    have := a.val_lt
    have : 2 ^ (64 * a.n) ≤ 2 ^ sh.toNat :=
      Nat.pow_le_pow_right (by lia) (by lia)
    lia


/-! ## Bitwise operations -/

public theorem BigNat.val_div_mod (a : BigNat) (q : Nat) : a.val / 2 ^ (64 * q) % 2 ^ 64 = a.digit q := by
  have hM := a.valUpTo_of_n_le (max a.n (q + 1)) (by lia)
  have hs := a.valUpTo_add (q + 1) (max a.n (q + 1) - (q + 1))
  rw [show q + 1 + (max a.n (q + 1) - (q + 1)) = max a.n (q + 1) by lia, hM, BigNat.valUpTo] at hs
  rw [hs, show 64 * (q + 1) = 64 * q + 64 by lia, Nat.pow_add]
  have hlo := a.valUpTo_lt q
  have hd := a.digit_lt q
  generalize a.valFrom (q + 1) (max a.n (q + 1) - (q + 1)) = R
  generalize a.valUpTo q = lo at *
  generalize a.digit q = d at *
  generalize (2 : Nat) ^ (64 * q) = Y at *
  rw [show lo + d * Y + Y * 2 ^ 64 * R = lo + Y * (d + 2 ^ 64 * R) by
      grind,
    div_pow_split _ _ _ hlo, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]

/-- Bit `j` of a value is bit `j % 64` of its digit `j / 64`. -/
public theorem BigNat.testBit_val (a : BigNat) (j : Nat) :
    a.val.testBit j = (a.digit (j / 64)).testBit (j % 64) := by
  rw [← a.val_div_mod (j / 64), Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    show j % 64 + 64 * (j / 64) = j by lia]
  simp [Nat.mod_lt j (show 64 > 0 by lia)]

public theorem getOr0_toNat (a : BigNat) (i : USize) : (getOr0 a i).toNat = a.digit i.toNat := by
  unfold getOr0
  split
  · exact BigNat.get_toNat _ _ _
  · next h =>
    have := not_lt_toNat h
    rw [BigNat.usize_toNat] at this
    rw [BigNat.digit_of_n_le _ _ this]; rfl

public theorem zipLoop_n (f : UInt64 → UInt64 → UInt64) (a b : BigNat) (n i : USize) (c : BigNat) (hc hi) :
    (zipLoop f a b n i c hc hi).n = c.n := by
  fun_induction zipLoop f a b n i c hc hi with
  | case1 i c hc hi h hi' ih => simpa using ih
  | case2 => rfl

public theorem zipLoop_digit (f : UInt64 → UInt64 → UInt64) (g : Nat → Nat → Nat)
    (hf : ∀ x y : UInt64, (f x y).toNat = g x.toNat y.toNat)
    (a b : BigNat) (n i : USize) (c : BigNat) (hc hi) (p : Nat) :
    (zipLoop f a b n i c hc hi).digit p =
      if i.toNat ≤ p ∧ p < n.toNat then g (a.digit p) (b.digit p) else c.digit p := by
  fun_induction zipLoop f a b n i c hc hi with
  | case1 i c hc hi h hi' ih =>
    have hsucc := toNat_succ_of_lt h
    rw [ih, BigNat.digit_set, hsucc]
    by_cases hp : p = i.toNat
    · subst hp
      rw [ite_eq_right (by lia), ite_eq_left rfl, ite_eq_left (by lia), hf, getOr0_toNat, getOr0_toNat]
    · rw [ite_eq_right hp]
      by_cases hq : i.toNat + 1 ≤ p ∧ p < n.toNat
      · rw [ite_eq_left hq, ite_eq_left (by lia)]
      · rw [ite_eq_right hq, ite_eq_right (by lia)]
  | case2 i c hc hi h =>
    have := not_lt_toNat h
    rw [ite_eq_right (by lia)]

public theorem zipWith_n (f : UInt64 → UInt64 → UInt64) (a b : BigNat) (n : USize) (hn) :
    (zipWith f a b n hn).n = n.toNat := by
  unfold zipWith; rw [zipLoop_n, BigNat.n_zeros]

public theorem zipWith_digit (f : UInt64 → UInt64 → UInt64) (g : Nat → Nat → Nat)
    (hf : ∀ x y : UInt64, (f x y).toNat = g x.toNat y.toNat) (a b : BigNat) (n : USize) (hn) (p : Nat) :
    (zipWith f a b n hn).digit p = if p < n.toNat then g (a.digit p) (b.digit p) else 0 := by
  unfold zipWith
  rw [zipLoop_digit f g hf, BigNat.digit_zeros]
  simp

public theorem ite_usize_min (a b : BigNat) :
    (if a.usize ≤ b.usize then a.usize else b.usize).toNat = min a.n b.n := by
  have ha := a.usize_toNat; have hb := b.usize_toNat
  split
  · next h => have := USize.le_iff_toNat_le.mp h; lia
  · next h =>
    have : ¬ a.usize.toNat ≤ b.usize.toNat := fun h' => h (USize.le_iff_toNat_le.mpr h')
    lia

public theorem ite_usize_max (a b : BigNat) :
    (if a.usize ≤ b.usize then b.usize else a.usize).toNat = max a.n b.n := by
  have ha := a.usize_toNat; have hb := b.usize_toNat
  split
  · next h => have := USize.le_iff_toNat_le.mp h; lia
  · next h =>
    have : ¬ a.usize.toNat ≤ b.usize.toNat := fun h' => h (USize.le_iff_toNat_le.mpr h')
    lia

public theorem val_land (a b : BigNat) : (land a b).val = a.val &&& b.val ∧ (land a b).IsNorm := by
  refine ⟨?_, BigNat.isNorm_normalize _⟩
  unfold land
  rw [BigNat.val_normalize]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [BigNat.testBit_val, zipWith_digit _ (· &&& ·) (fun x y => UInt64.toNat_and x y), ite_usize_min,
    Nat.testBit_and, BigNat.testBit_val, BigNat.testBit_val]
  split
  · rw [Nat.testBit_and]
  · next hp =>
    rcases (show a.n ≤ j / 64 ∨ b.n ≤ j / 64 by lia) with h | h <;>
      simp [BigNat.digit_of_n_le _ _ h]

public theorem val_xor (a b : BigNat) : (xor a b).val = a.val ^^^ b.val ∧ (xor a b).IsNorm := by
  refine ⟨?_, BigNat.isNorm_normalize _⟩
  unfold xor
  rw [BigNat.val_normalize]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [BigNat.testBit_val, zipWith_digit _ (· ^^^ ·) (fun x y => UInt64.toNat_xor x y), ite_usize_max,
    Nat.testBit_xor, BigNat.testBit_val, BigNat.testBit_val]
  split
  · rw [Nat.testBit_xor]
  · next hp =>
    simp [BigNat.digit_of_n_le a (j / 64) (by lia), BigNat.digit_of_n_le b (j / 64) (by lia)]

public theorem val_lor (a b : BigNat) (ha : a.IsNorm) (hb : b.IsNorm) :
    (lor a b).val = a.val ||| b.val ∧ (lor a b).IsNorm := by
  have hdig := zipWith_digit _ (· ||| ·) (fun x y => UInt64.toNat_or x y) a b
    (if a.usize ≤ b.usize then b.usize else a.usize) (by rw [ite_usize_max]; exact Nat.le_refl _)
  have hn := zipWith_n (· ||| ·) a b (if a.usize ≤ b.usize then b.usize else a.usize)
    (by rw [ite_usize_max]; exact Nat.le_refl _)
  replace hn := hn.trans (ite_usize_max a b)
  unfold lor
  refine ⟨?_, ?_⟩
  · apply Nat.eq_of_testBit_eq
    intro j
    rw [BigNat.testBit_val, hdig, ite_usize_max, Nat.testBit_or, BigNat.testBit_val, BigNat.testBit_val]
    split
    · rw [Nat.testBit_or]
    · next hp =>
      simp [BigNat.digit_of_n_le a (j / 64) (by lia), BigNat.digit_of_n_le b (j / 64) (by lia)]
  · unfold BigNat.IsNorm
    rw [hn, hdig, ite_usize_max]
    rcases Nat.eq_zero_or_pos (max a.n b.n) with h0 | h0
    · exact Or.inl h0
    · refine Or.inr fun h => ?_
      rw [ite_eq_left (by lia), Nat.or_eq_zero_iff] at h
      rcases Nat.le_total b.n a.n with hle | hle
      · rcases ha with ha | ha
        · lia
        · exact ha (by rw [show a.n - 1 = max a.n b.n - 1 by lia]; exact h.1)
      · rcases hb with hb | hb
        · lia
        · exact hb (by rw [show b.n - 1 = max a.n b.n - 1 by lia]; exact h.2)


/-! ## Single-digit operations -/

public theorem mulAddSmallLoop_spec (a : BigNat) (la : USize) (hla) (m : UInt64) (hm : m.toNat < 2 ^ 64)
    (i : USize) (k : UInt64) (c : BigNat) (hc hi) (hk : k.toNat < 2 ^ 64) (k₀ : Nat)
    (hinv : c.valUpTo i.toNat + k.toNat * 2 ^ (64 * i.toNat) = a.valUpTo i.toNat * m.toNat + k₀) :
    (mulAddSmallLoop a la hla m i k c hc hi).valUpTo (la.toNat + 1) = a.val * m.toNat + k₀ ∧
      (mulAddSmallLoop a la hla m i k c hc hi).n = c.n := by
  fun_induction mulAddSmallLoop a la hla m i k c hc hi with
  | case1 i k c hc hi h hi' p ih =>
    have hga : (a.get i (by lia)).toNat = a.digit i.toNat := BigNat.get_toNat _ _ _
    have hx := a.digit_lt i.toNat
    have hb := mul_step _ _ 0 _ hx hm (by lia) hk
    have hcarry : p.2.toNat = (a.digit i.toNat * m.toNat + k.toNat) / 2 ^ 64 := by
      simp only [p, toNat_mulAdd_snd, hga, UInt64.toNat_zero, Nat.add_zero]
    have hst : p.1.toNat = (a.digit i.toNat * m.toNat + k.toNat) % 2 ^ 64 := by
      simp only [p, toNat_mulAdd_fst, hga, UInt64.toNat_zero, Nat.add_zero]
    obtain ⟨h1, h2⟩ := ih (by rw [hcarry]; lia) (by
      rw [toNat_succ_of_lt h, BigNat.valUpTo_set_succ, hst, hcarry, BigNat.valUpTo,
        show 64 * (i.toNat + 1) = 64 * i.toNat + 64 by lia, Nat.pow_add]
      have hdm := Nat.div_add_mod (a.digit i.toNat * m.toNat + k.toNat) (2 ^ 64)
      generalize (2 : Nat) ^ (64 * i.toNat) = X at *
      grind)
    exact ⟨h1, by simpa using h2⟩
  | case2 i k c hc hi h =>
    have hle := not_lt_toNat h
    have hil : i.toNat = la.toNat := by lia
    refine ⟨?_, by simp⟩
    rw [BigNat.valUpTo_set_succ, ← hil, hinv, hil, BigNat.valUpTo_of_n_le a la.toNat (by lia)]

/-- `mulAddSmall` does not run out of memory if the result fits into `maxBytes`. -/
public theorem mulAddSmall_ok (a : BigNat) (m k : UInt64) (h : (a.n + 1) * 8 ≤ maxBytes) :
    (mulAddSmall a m k).ok := by
  unfold mulAddSmall
  rw [dite_eq_left h]
  trivial

/-- `mulAddSmall` computes `a * m + k` unless it runs out of memory. -/
public theorem val_mulAddSmall (a : BigNat) (m k : UInt64) (hok : (mulAddSmall a m k).ok) :
    (mulAddSmall a m k).get.val = a.val * m.toNat + k.toNat ∧
      (mulAddSmall a m k).get.IsNorm := by
  revert hok
  unfold mulAddSmall
  split
  case isFalse => exact False.elim
  rename_i h
  intro _
  rw [Res.pure_get]
  refine ⟨?_, BigNat.isNorm_normalize _⟩
  rw [BigNat.val_normalize]
  obtain ⟨h1, h2⟩ := mulAddSmallLoop_spec a a.usize a.usize_toNat m m.toNat_lt 0 k _ _ _ k.toNat_lt k.toNat
    (by simp [BigNat.valUpTo])
  rw [BigNat.val, h2, BigNat.n_zeros, a.usize_succ_toNat, ← a.usize_toNat]
  simpa using h1

public theorem BigNat.val_set_of_zero (c : BigNat) (p : USize) (h) (v : UInt64) (hz : c.digit p.toNat = 0) :
    (c.set p h v).val = c.val + v.toNat * 2 ^ (64 * p.toNat) := by
  have := c.valUpTo_set p h v c.n h
  rw [hz] at this
  rw [BigNat.val, BigNat.val, show (c.set p h v).n = c.n by simp]
  lia

public theorem div1Loop_spec (a : BigNat) (d : UInt64) (hd0 : 0 < d.toNat) (j : USize) (hj) (r : UInt64) (q : BigNat) (hq) (hr : r.toNat < d.toNat)
    (hz : ∀ p, p < j.toNat → q.digit p = 0)
    (hinv : a.val = a.valUpTo j.toNat + q.val * d.toNat + r.toNat * 2 ^ (64 * j.toNat)) :
    a.val = (div1Loop a d j hj r q hq).1.val * d.toNat + (div1Loop a d j hj r q hq).2.toNat ∧
      (div1Loop a d j hj r q hq).2.toNat < d.toNat := by
  fun_induction div1Loop a d j hj r q hq with
  | case1 j hj r q hq h hj0 hp p ih =>
    have hga : (a.get (j - 1) (by lia)).toNat = a.digit (j.toNat - 1) := by
      rw [BigNat.get_toNat, hp]
    have hx := a.digit_lt (j.toNat - 1)
    have hqd : p.1.toNat = (r.toNat * 2 ^ 64 + a.digit (j.toNat - 1)) / d.toNat := by
      simp only [p, toNat_divStep_fst _ _ _ hr, hga]
    have hmd : p.2.toNat = (r.toNat * 2 ^ 64 + a.digit (j.toNat - 1)) % d.toNat := by
      simp only [p, toNat_divStep_snd _ _ _ hr, hga]
    apply ih (by rw [hmd]; exact Nat.mod_lt _ hd0)
    · intro p hpj
      rw [BigNat.digit_set, ite_eq_right (by rw [hp]; lia), hz p (by lia)]
    · rw [BigNat.val_set_of_zero _ _ _ _ (by rw [hp]; exact hz _ (by lia)), hqd, hmd, hp]
      have hv : a.valUpTo j.toNat = a.valUpTo (j.toNat - 1) + a.digit (j.toNat - 1) * 2 ^ (64 * (j.toNat - 1)) := by
        conv => lhs; rw [show j.toNat = (j.toNat - 1) + 1 by lia]
        rfl
      rw [hv, show 64 * j.toNat = 64 * (j.toNat - 1) + 64 by lia, Nat.pow_add] at hinv
      have hdm := Nat.div_add_mod (r.toNat * 2 ^ 64 + a.digit (j.toNat - 1)) d.toNat
      generalize (2 : Nat) ^ (64 * (j.toNat - 1)) = X at *
      generalize (r.toNat * 2 ^ 64 + a.digit (j.toNat - 1)) / d.toNat = Q at *
      generalize (r.toNat * 2 ^ 64 + a.digit (j.toNat - 1)) % d.toNat = R at *
      grind
  | case2 j hj r q hq h =>
    have : j.toNat = 0 := by
      have := not_lt_toNat h; simp at this; lia
    rw [this] at hinv
    refine ⟨?_, hr⟩
    simpa [BigNat.valUpTo] using hinv

/-- `divModSmall` computes quotient and remainder by a nonzero digit. -/
public theorem val_divModSmall (a : BigNat) (d : UInt64) (hd : 0 < d.toNat) :
    (divModSmall a d).1.val = a.val / d.toNat ∧ (divModSmall a d).2.toNat = a.val % d.toNat ∧
      (divModSmall a d).1.IsNorm := by
  have hdl := d.toNat_lt
  obtain ⟨h1, h2⟩ := div1Loop_spec a d hd a.usize
    a.usize_le 0 (BigNat.zeros a.usize (by rw [a.usize_toNat]; exact a.n_le)) _ (by simpa using hd)
    (fun p _ => BigNat.digit_zeros _ _ _)
    (by rw [BigNat.valUpTo_of_n_le a a.usize.toNat (by rw [a.usize_toNat]; exact Nat.le_refl _),
          BigNat.val, BigNat.val, BigNat.valUpTo_zeros]
        simp)
  unfold divModSmall
  dsimp only
  refine ⟨?_, ?_, BigNat.isNorm_normalize _⟩
  · rw [BigNat.val_normalize, h1, Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt h2,
      Nat.zero_add]
  · rw [h1, Nat.add_comm,
      Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt h2]

/-- One digit of `divExactLoop`: `qi * d + b = x + b' * 2^64` for the new borrow `b'`. -/
public theorem divExact_digit (x b d dinv : UInt64) (hinv : d * dinv = 1) :
    ((x - b) * dinv).toNat * d.toNat + b.toNat =
      x.toNat + (((x - b) * dinv).mulHi d + (if x < b then 1 else 0)).toNat * 2 ^ 64 := by
  have hm := UInt64.toNat_mulHi_mul_add ((x - b) * dinv) d
  have hlo : (x - b) * dinv * d = x - b := by
    rw [UInt64.mul_assoc, UInt64.mul_comm dinv d, hinv, UInt64.mul_one]
  rw [hlo] at hm
  have hq := ((x - b) * dinv).toNat_lt
  have hd := d.toNat_lt
  have hx := x.toNat_lt
  have hb := b.toNat_lt
  have hp : ((x - b) * dinv).toNat * d.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by lia) (by lia)
  have hsub := UInt64.toNat_sub x b
  have hlt : (x < b) ↔ x.toNat < b.toNat := UInt64.lt_iff_toNat_lt
  rw [UInt64.toNat_add, toNat_ite_01]
  rw [two_pow_64] at *
  by_cases h : x.toNat < b.toNat
  · simp only [hlt.mpr h, ↓reduceIte]
    rw [Nat.mod_eq_of_lt (show 18446744073709551616 - b.toNat + x.toNat < 18446744073709551616 by lia)] at hsub
    rw [Nat.mod_eq_of_lt (by lia)]
    lia
  · simp only [show ¬ (x < b) from fun h' => h (hlt.mp h'), ↓reduceIte]
    rw [show 18446744073709551616 - b.toNat + x.toNat = (x.toNat - b.toNat) + 18446744073709551616 by lia,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by lia)] at hsub
    rw [Nat.mod_eq_of_lt (by lia)]
    lia

public theorem divExactLoop_spec (a : BigNat) (d dinv : UInt64) (hinv : d * dinv = 1) (la : USize)
    (hla) (i : USize) (hi) (b : UInt64) (q : BigNat) (hq)
    (hv : q.valUpTo i.toNat * d.toNat = a.valUpTo i.toNat + b.toNat * 2 ^ (64 * i.toNat)) :
    ∃ b' : Nat, (divExactLoop a d dinv la hla i hi b q hq).valUpTo la.toNat * d.toNat =
        a.val + b' * 2 ^ (64 * la.toNat) ∧ (divExactLoop a d dinv la hla i hi b q hq).n = q.n := by
  fun_induction divExactLoop a d dinv la hla i hi b q hq with
  | case1 i hi b q hq h hi' x qi ih =>
    simp only [dite_eq_ite] at ih ⊢
    have hga : x.toNat = a.digit i.toNat := BigNat.get_toNat _ _ _
    have hstep : qi.toNat * d.toNat + b.toNat =
        x.toNat + (qi.mulHi d + (if x < b then 1 else 0)).toNat * 2 ^ 64 :=
      divExact_digit x b d dinv hinv
    obtain ⟨b', h1, h2⟩ := ih (by
      rw [toNat_succ_of_lt h, BigNat.valUpTo_set_succ, BigNat.valUpTo,
        show 64 * (i.toNat + 1) = 64 * i.toNat + 64 by lia, Nat.pow_add, ← hga]
      generalize (2 : Nat) ^ (64 * i.toNat) = X at *
      generalize (qi.mulHi d + (if x < b then 1 else 0)).toNat = B' at *
      have e1 := congrArg (· * X) hstep
      simp only [Nat.add_mul] at e1
      rw [Nat.add_mul, hv]
      grind)
    exact ⟨b', h1, by simpa using h2⟩
  | case2 i hi b q hq h =>
    have hle := not_lt_toNat h
    have hil : i.toNat = la.toNat := by lia
    refine ⟨b.toNat, ?_, rfl⟩
    rw [← hil, hv, hil, BigNat.valUpTo_of_n_le a la.toNat (by lia)]

/--
`divExact` divides exactly by an odd digit `d` with inverse `dinv` modulo `2^64`, if `d` divides the
dividend.
-/
public theorem val_divExact (a : BigNat) (d dinv : UInt64) (hinv : d * dinv = 1)
    (hodd : d.toNat % 2 = 1) (Q : Nat) (hQ : d.toNat * Q = a.val) :
    (divExact a d dinv).val = Q ∧ (divExact a d dinv).IsNorm := by
  unfold divExact
  refine ⟨?_, BigNat.isNorm_normalize _⟩
  rw [BigNat.val_normalize]
  obtain ⟨b', h1, h2⟩ := divExactLoop_spec a d dinv hinv a.usize a.usize_toNat 0 (by simp) 0
    (BigNat.zeros a.usize (by rw [a.usize_toNat]; exact a.n_le)) (by rw [BigNat.n_zeros])
    (by simp [BigNat.valUpTo])
  generalize divExactLoop a d dinv a.usize a.usize_toNat 0 (by simp) 0
    (BigNat.zeros a.usize (by rw [a.usize_toNat]; exact a.n_le)) (by rw [BigNat.n_zeros]) = R at h1 h2
  have hRn : R.n = a.n := by rw [h2, BigNat.n_zeros, a.usize_toNat]
  rw [a.usize_toNat, show R.valUpTo a.n = R.val by rw [BigNat.val, hRn]] at h1
  have hR := R.val_lt
  have hA := a.val_lt
  rw [hRn] at hR
  have hcop : Nat.Coprime (2 ^ (64 * a.n)) d.toNat := by
    apply Nat.Coprime.pow_left
    show Nat.gcd 2 d.toNat = 1
    rw [Nat.gcd_rec, hodd]
    rfl
  generalize 2 ^ (64 * a.n) = X at *
  have hd0 : 0 < d.toNat := by lia
  have hQX : Q < X := by
    have : Q ≤ d.toNat * Q := Nat.le_mul_of_pos_left Q hd0
    lia
  have hge : Q ≤ R.val := by
    refine Nat.le_of_not_lt fun hc => ?_
    have : d.toNat * R.val < d.toNat * Q := Nat.mul_lt_mul_of_pos_left hc hd0
    rw [Nat.mul_comm] at this
    lia
  have hdvd : X ∣ d.toNat * (R.val - Q) := by
    rw [Nat.mul_sub, Nat.mul_comm d.toNat R.val, h1, hQ]
    exact ⟨b', by rw [Nat.add_sub_cancel_left, Nat.mul_comm]⟩
  have := Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hdvd) (by lia)
  lia

public theorem BigNat.valFrom_lt (a : BigNat) (q i : Nat) : a.valFrom q i < 2 ^ (64 * i) := by
  induction i with
  | zero => simp [BigNat.valFrom]
  | succ i ih =>
    rw [BigNat.valFrom, show 64 * (i + 1) = 64 * i + 64 by lia, Nat.pow_add]
    have hd := a.digit_lt (q + i)
    have h1 : a.digit (q + i) * 2 ^ (64 * i) ≤ (2 ^ 64 - 1) * 2 ^ (64 * i) :=
      Nat.mul_le_mul_right _ (by lia)
    have h2 : (2 ^ 64 - 1) * 2 ^ (64 * i) + 2 ^ (64 * i) = 2 ^ (64 * i) * 2 ^ 64 := by
      rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm (2 ^ (64 * i))]
      have : 2 ^ (64 * i) ≤ 2 ^ 64 * 2 ^ (64 * i) := Nat.le_mul_of_pos_left _ (by simp)
      lia
    lia

public theorem UInt64.toNat_log2' (a : UInt64) : a.log2.toNat = Nat.log2 a.toNat := by
  unfold UInt64.log2 Fin.log2; rfl

public theorem BigNat.n_pos_of_val_pos (b : BigNat) (hpos : 0 < b.val) : 0 < b.n := by
  rcases Nat.eq_zero_or_pos b.n with h0 | h0
  · rw [BigNat.val, h0] at hpos; exact absurd hpos (Nat.lt_irrefl 0)
  · exact h0

public theorem div_mod_of_eq {a b Q R : Nat} (hb : 0 < b) (h : a = Q * b + R) (hR : R < b) :
    a / b = Q ∧ a % b = R := by
  subst h
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hR, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hR]

public theorem cmp_gt_iff (x y : BigNat) (hx : x.IsNorm) (hy : y.IsNorm) :
    (cmp x y == .gt) = true ↔ y.val < x.val := by
  rw [cmp_spec x y hx hy]
  constructor
  · intro h; exact Nat.compare_eq_gt.mp (by simpa using h)
  · intro h; simp [Nat.compare_eq_gt.mpr h]

public theorem cmp_ne_lt_iff (x y : BigNat) (hx : x.IsNorm) (hy : y.IsNorm) :
    (cmp x y != .lt) = true ↔ y.val ≤ x.val := by
  rw [cmp_spec x y hx hy]
  constructor
  · intro h
    have : compare x.val y.val ≠ .lt := by simpa using h
    exact Nat.not_lt.mp (fun h' => this (Nat.compare_eq_lt.mpr h'))
  · intro h
    have : compare x.val y.val ≠ .lt := fun h' => Nat.not_lt.mpr h (Nat.compare_eq_lt.mp h')
    simpa using this

public theorem div_mod_of_le_lt {a b q : Nat} (hb : 0 < b) (h1 : q * b ≤ a) (h2 : a < q * b + b) :
    a / b = q ∧ a % b = a - q * b :=
  div_mod_of_eq hb (by lia) (by lia)

public theorem toNat_shift31 (x : UInt64) : (63 - x.log2).toNat = 63 - Nat.log2 x.toNat := by
  have h : Nat.log2 x.toNat ≤ 63 := by
    rcases Nat.eq_zero_or_pos x.toNat with h0 | h0
    · rw [h0]; simp [Nat.log2_zero]
    · have := (Nat.log2_lt (by lia)).mpr x.toNat_lt; lia
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_log2']; simpa using h)),
    UInt64.toNat_log2']
  simp

public theorem val_ofWords2 (lo hi : UInt64) :
    (ofWords2 lo hi).val = lo.toNat + hi.toNat * 2 ^ 64 ∧ (ofWords2 lo hi).IsNorm := by
  refine ⟨?_, BigNat.isNorm_normalize _⟩
  unfold ofWords2
  rw [BigNat.val_normalize, BigNat.val]
  simp [BigNat.valUpTo, BigNat.digit_set, two_usize_toNat]

end Lean.Runtime.Big
