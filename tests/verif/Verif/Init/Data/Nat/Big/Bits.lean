module

import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Wide
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
public import Verif.Init.Data.Nat.Big.Basic

/-!
Correctness of the bit queries `log2`, `trailingZeros` and `low64`, and facts about numbers of at
most two digits.
-/

namespace Lean.Runtime.Big

public theorem BigNat.n_mul_32_lt (a : BigNat) : a.n * 64 < USize.size := by
  have := maxBytes_lt; have := a.n_le; lia

public theorem shl5_toNat (i : USize) (h : i.toNat * 64 < USize.size) : (i <<< 6).toNat = i.toNat * 64 := by
  have e : (6 : USize).toNat % System.Platform.numBits = 6 := by
    rcases System.Platform.numBits_eq with e | e <;> simp [e]
  rw [USize.toNat_shiftLeft, e, Nat.shiftLeft_eq, ← USize.size_eq_two_pow, Nat.mod_eq_of_lt (by lia)]

/-- Converting a small `UInt64` to `USize` loses nothing, on 32-bit platforms too. -/
public theorem toNat_toUSize_of_lt (x : UInt64) (h : x.toNat < 2 ^ 32) : x.toUSize.toNat = x.toNat := by
  rw [UInt64.toNat_toUSize]
  apply Nat.mod_eq_of_lt
  have : 2 ^ 32 ≤ 2 ^ System.Platform.numBits :=
    Nat.pow_le_pow_right (by decide) (by rcases System.Platform.numBits_eq with e | e <;> lia)
  lia

public theorem BigNat.val_top (a : BigNat) (h : 0 < a.n) :
    a.val = a.valUpTo (a.n - 1) + a.digit (a.n - 1) * 2 ^ (64 * (a.n - 1)) := by
  have e : a.valUpTo (a.n - 1 + 1) =
      a.valUpTo (a.n - 1) + a.digit (a.n - 1) * 2 ^ (64 * (a.n - 1)) := by rw [BigNat.valUpTo]
  rw [show a.n - 1 + 1 = a.n by lia] at e
  exact e

/-- `log2` computes `Nat.log2`. -/
public theorem log2_spec (a : BigNat) (ha : a.IsNorm) : (log2 a).toNat = Nat.log2 a.val := by
  unfold log2
  dsimp only
  split
  · next h =>
    have : a.n = 0 := by have := a.usize_toNat; rw [h] at this; simpa using this.symm
    rw [BigNat.val, this]; rfl
  · next h =>
    have hn : 0 < a.n := by
      have : a.usize.toNat ≠ 0 := fun h' => h (USize.toNat_inj.mp (by simpa using h'))
      rw [a.usize_toNat] at this; lia
    have hp : (a.usize - 1).toNat = a.n - 1 := by rw [toNat_pred (by rw [a.usize_toNat]; lia), a.usize_toNat]
    have hsz := a.n_mul_32_lt
    have htop : a.digit (a.n - 1) ≠ 0 := by
      rcases ha with h' | h'
      · lia
      · exact h'
    have hg : (a.get (a.usize - 1) (by lia)).toNat = a.digit (a.n - 1) := by rw [BigNat.get_toNat, hp]
    have hL := Nat.lt_log2_self (n := a.digit (a.n - 1))
    have hL1 := Nat.log2_self_le htop
    have hL3 : Nat.log2 (a.digit (a.n - 1)) < 64 := (Nat.log2_lt htop).mpr (a.digit_lt _)
    have hsmall : ((a.get (a.usize - 1) (by lia)).log2).toNat < 2 ^ 32 := by
      rw [UInt64.toNat_log2', hg]; lia
    rw [toNat_add_of_lt_size (by
        rw [shl5_toNat _ (by rw [hp]; lia), toNat_toUSize_of_lt _ hsmall, UInt64.toNat_log2', hg]
        lia),
      shl5_toNat _ (by rw [hp]; lia), toNat_toUSize_of_lt _ hsmall, UInt64.toNat_log2', hg, hp]
    have hv := a.val_top hn
    have hlo := a.valUpTo_lt (a.n - 1)
    have hv0 : a.val ≠ 0 := by
      have : 1 ≤ a.digit (a.n - 1) * 2 ^ (64 * (a.n - 1)) :=
        Nat.mul_pos (Nat.pos_of_ne_zero htop) (Nat.two_pow_pos _)
      lia
    clear hsmall hg
    generalize a.digit (a.n - 1) = top at *
    generalize hX : 2 ^ (64 * (a.n - 1)) = X at hv hlo
    generalize Nat.log2 top = L at *
    apply Nat.le_antisymm
    · refine (Nat.le_log2 hv0).mpr ?_
      rw [Nat.pow_add, show (a.n - 1) * 64 = 64 * (a.n - 1) by lia, hX, hv]
      rw [Nat.mul_comm X]
      exact Nat.le_trans (Nat.mul_le_mul_right X hL1) (Nat.le_add_left _ _)
    · refine Nat.le_of_lt_succ ((Nat.log2_lt hv0).mpr ?_)
      rw [Nat.succ_eq_add_one, show (a.n - 1) * 64 + L + 1 = 64 * (a.n - 1) + (L + 1) by lia,
        Nat.pow_add, hX, hv]
      have h1 : top * X + X ≤ 2 ^ (L + 1) * X := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right X hL
      rw [Nat.mul_comm X]
      lia

public theorem ctz64_spec (x : UInt64) (i : USize) (hi) (hx : x ≠ 0) (hlt : x.toNat < 2 ^ (64 - i.toNat)) :
    i.toNat ≤ (ctz64 x i hi).toNat ∧ (ctz64 x i hi).toNat < 64 ∧
      x.toNat.testBit ((ctz64 x i hi).toNat - i.toNat) = true ∧
      ∀ j, j < (ctz64 x i hi).toNat - i.toNat → x.toNat.testBit j = false := by
  have hx' : x.toNat ≠ 0 := fun h => hx (UInt64.toNat_inj.mp (by rw [h]; rfl))
  fun_induction ctz64 x i hi with
  | case1 x i hi h hi32 h32 ih =>
    have hs : (x >>> 1).toNat = x.toNat / 2 := by
      simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    have hb : x.toNat % 2 = 0 := by
      have := congrArg UInt64.toNat h.2
      simpa [UInt64.toNat_and] using this
    have hsucc : (i + 1).toNat = i.toNat + 1 := toNat_succ_of_lt_size (by lia)
    have hx2 : x >>> 1 ≠ 0 := fun h0 => hx' (by
      have := congrArg UInt64.toNat h0; rw [hs] at this; simp at this; lia)
    obtain ⟨r1, r2, r3, r4⟩ := ih hx2 (by
      rw [hs, hsucc, show 64 - (i.toNat + 1) = 64 - i.toNat - 1 by lia]
      have : 2 ^ (64 - i.toNat) = 2 ^ (64 - i.toNat - 1) * 2 := by
        rw [← Nat.pow_succ]; congr 1; lia
      lia) (fun h0 => by rw [hs] at h0; lia)
    rw [hsucc, hs] at *
    refine ⟨by lia, r2, ?_, ?_⟩
    · rw [show (ctz64 (x >>> 1) (i + 1) _).toNat - i.toNat =
          (ctz64 (x >>> 1) (i + 1) _).toNat - (i.toNat + 1) + 1 by lia, ← Nat.testBit_div_two]
      exact r3
    · intro j hj
      rcases j with _ | j
      · simp [Nat.testBit_zero, hb]
      · rw [← Nat.testBit_div_two]; exact r4 j (by lia)
  | case2 x i hi h =>
    have hi32 : i.toNat < 64 := by
      rcases Nat.lt_or_ge i.toNat 64 with h' | h'
      · exact h'
      · exfalso
        rw [show 64 - i.toNat = 0 by lia] at hlt
        simp at hlt; exact hx' (by lia)
    have hb : x.toNat % 2 = 1 := by
      have h1 : ¬ x &&& 1 = 0 := fun h0 => h ⟨by
        have e32 : (64 : USize).toNat = 64 := by
          rcases System.Platform.numBits_eq with e | e <;> simp [USize.toNat_ofNat, e]
        exact USize.lt_iff_toNat_lt.mpr (by lia), h0⟩
      have : (x &&& 1).toNat ≠ 0 := fun h0 => h1 (UInt64.toNat_inj.mp (by rw [h0]; rfl))
      simp [UInt64.toNat_and] at this
      lia
    refine ⟨Nat.le_refl _, hi32, ?_, fun j hj => by lia⟩
    simp [Nat.testBit_zero, hb]

public theorem trailingZerosLoop_spec (a : BigNat) (hv : a.val ≠ 0) (i : USize) (hi)
    (hz : ∀ p, p < i.toNat → a.digit p = 0) :
    a.val.testBit (trailingZerosLoop a i hi).toNat = true ∧
      ∀ j, j < (trailingZerosLoop a i hi).toNat → a.val.testBit j = false := by
  have hsz := a.n_mul_32_lt
  fun_induction trailingZerosLoop a i hi with
  | case1 i hi h hi' x hx ih =>
    have hsucc : (i + 1).toNat = i.toNat + 1 := toNat_succ_of_lt_size (by lia)
    refine ih (fun p hp => ?_)
    rw [hsucc] at hp
    rcases Nat.lt_or_ge p i.toNat with h' | h'
    · exact hz p h'
    · have : p = i.toNat := by lia
      subst this
      rw [← BigNat.get_toNat a i hi']
      have : x = 0 := by simpa using hx
      simp [x] at this
      rw [this]; rfl
  | case2 i hi h hi' x hx =>
    have hx0 : x ≠ 0 := by simpa using hx
    have hxd : x.toNat = a.digit i.toNat := BigNat.get_toNat a i hi'
    obtain ⟨-, r2, r3, r4⟩ := ctz64_spec x 0 (by simp) hx0 (by simpa using x.toNat_lt)
    simp only [USize.toNat_zero, Nat.sub_zero] at r3 r4
    have hr : ((i <<< 6) + ctz64 x 0 (by simp)).toNat = i.toNat * 64 + (ctz64 x 0 (by simp)).toNat := by
      rw [toNat_add_of_lt_size (by rw [shl5_toNat _ (by lia)]; lia), shl5_toNat _ (by lia)]
    rw [hr]
    generalize (ctz64 x 0 _).toNat = r at r2 r3 r4 ⊢
    refine ⟨?_, fun j hj => ?_⟩
    · rw [BigNat.testBit_val, show (i.toNat * 64 + r) / 64 = i.toNat by lia,
        show (i.toNat * 64 + r) % 64 = r by lia, ← hxd]
      exact r3
    · rw [BigNat.testBit_val]
      rcases Nat.lt_or_ge (j / 64) i.toNat with h' | h'
      · rw [hz _ h']; exact Nat.zero_testBit _
      · rw [show j / 64 = i.toNat by lia, ← hxd]
        exact r4 _ (by lia)
  | case3 i hi h =>
    exfalso
    have hle := not_lt_toNat h
    rw [a.usize_toNat] at hle
    apply hv
    rw [BigNat.val, BigNat.valUpTo_eq_of_zero a 0 a.n (Nat.zero_le _) (fun p _ hp => hz p (by lia))]
    rfl

/-- `trailingZeros` is the index of the lowest set bit. -/
public theorem trailingZeros_spec (a : BigNat) (hv : a.val ≠ 0) :
    a.val.testBit (trailingZeros a).toNat = true ∧
      ∀ j, j < (trailingZeros a).toNat → a.val.testBit j = false :=
  trailingZerosLoop_spec a hv 0 _ (fun p hp => by simp at hp)

/-- `low64` is the value modulo `2^64`. -/
public theorem low64_spec (a : BigNat) : (low64 a).toNat = a.val % 2 ^ 64 := by
  unfold low64
  rw [getOr0_toNat, USize.toNat_zero, ← a.val_div_mod 0]
  simp

public theorem shr1_toNat (e : USize) : (e >>> 1).toNat = e.toNat / 2 := by
  have e1 : (1 : USize).toNat % System.Platform.numBits = 1 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  rw [USize.toNat_shiftRight, e1, Nat.shiftRight_eq_div_pow]

/-! ## Bit length -/

/-- `bitLen` computes the number of significant bits. -/
public theorem bitLen_spec (b : BigNat) (hb : b.IsNorm) (hpos : 0 < b.val) :
    (bitLen b).toNat = Nat.log2 b.val + 1 := by
  have hn := b.n_pos_of_val_pos hpos
  have hu : b.usize ≠ 0 := fun h => by
    have := b.usize_toNat; rw [h] at this; simp at this; lia
  have e : bitLen b = log2 b + 1 := by
    unfold bitLen log2
    simp only [hu, dite_false]
  have hlt : Nat.log2 b.val < 64 * b.n := (Nat.log2_lt (by lia)).mpr b.val_lt
  have := b.n_mul_32_lt
  rw [e, toNat_succ_of_lt_size (by rw [log2_spec b hb]; lia), log2_spec b hb]

public theorem bitLen_facts (b : BigNat) (hb : b.IsNorm) (hpos : 0 < b.val) :
    1 ≤ (bitLen b).toNat ∧ (bitLen b).toNat ≤ 64 * b.n ∧ b.val < 2 ^ (bitLen b).toNat ∧
      2 ^ ((bitLen b).toNat - 1) ≤ b.val := by
  rw [bitLen_spec b hb hpos]
  have hlt : Nat.log2 b.val < 64 * b.n := (Nat.log2_lt (by lia)).mpr b.val_lt
  refine ⟨by lia, by lia, Nat.lt_log2_self, ?_⟩
  rw [Nat.add_sub_cancel]
  exact Nat.log2_self_le (by lia)

public theorem maxBytes_lt' : maxBytes * 8 + 393216 < USize.size := by
  have : USize.size = 2 ^ System.Platform.numBits := rfl
  rcases System.Platform.numBits_eq with h | h <;> simp [maxBytes, this, h]

/-! ## Numbers of at most two digits -/

public theorem one_toNat : (1 : USize).toNat = 1 := by
  rcases System.Platform.numBits_eq with h | h <;> simp [USize.toNat_ofNat, h]

public theorem usize_le_one (a : BigNat) : a.usize ≤ 1 ↔ a.n ≤ 1 := by
  rw [USize.le_iff_toNat_le, a.usize_toNat, one_toNat]

public theorem val_of_n_le_one (a : BigNat) (h : a.n ≤ 1) : (low64 a).toNat = a.val := by
  rw [low64_spec, Nat.mod_eq_of_lt]
  have := a.val_lt
  have : 2 ^ (64 * a.n) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by lia) (by lia)
  lia

/-- The number with the digits `l` and `h`. -/
@[expose] public def val21 (h l : UInt64) : Nat := h.toNat * 2 ^ 64 + l.toNat

public theorem val21_lt (h l : UInt64) : val21 h l < 2 ^ 128 := by
  unfold val21; have := h.toNat_lt; have := l.toNat_lt; lia

public theorem val21_getOr0 (a : BigNat) (h : a.n ≤ 2) :
    val21 (getOr0 a 1) (getOr0 a 0) = a.val := by
  unfold val21
  rw [getOr0_toNat, getOr0_toNat, ← BigNat.valUpTo_of_n_le a 2 h]
  simp [BigNat.valUpTo]
  lia

public theorem n_le_two (a : BigNat) (h : a.usize ≤ 2) : a.n ≤ 2 := by
  have := USize.le_iff_toNat_le.mp h
  rw [a.usize_toNat, two_usize_toNat] at this
  exact this

end Lean.Runtime.Big
