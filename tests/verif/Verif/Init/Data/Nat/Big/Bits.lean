module

import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Wide
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
public import Verif.Init.Data.Nat.Big.Newton

/-!
Correctness of the bit queries `log2`, `trailingZeros` and `low64`, and the memory bound of
`divMod`, which depends on the bit length.
-/

namespace Lean.Runtime.Big

public theorem BigNat.n_mul_32_lt (a : BigNat) : a.n * 64 < USize.size := by
  have := maxBytes_lt; have := a.n_le; omega

public theorem shl5_toNat (i : USize) (h : i.toNat * 64 < USize.size) : (i <<< 6).toNat = i.toNat * 64 := by
  have e : (6 : USize).toNat % System.Platform.numBits = 6 := by
    rcases System.Platform.numBits_eq with e | e <;> simp [e]
  rw [USize.toNat_shiftLeft, e, Nat.shiftLeft_eq, ← USize.size_eq_two_pow, Nat.mod_eq_of_lt (by omega)]

/-- Converting a small `UInt64` to `USize` loses nothing, on 32-bit platforms too. -/
public theorem toNat_toUSize_of_lt (x : UInt64) (h : x.toNat < 2 ^ 32) : x.toUSize.toNat = x.toNat := by
  rw [UInt64.toNat_toUSize]
  apply Nat.mod_eq_of_lt
  have : 2 ^ 32 ≤ 2 ^ System.Platform.numBits :=
    Nat.pow_le_pow_right (by decide) (by rcases System.Platform.numBits_eq with e | e <;> omega)
  omega

public theorem BigNat.val_top (a : BigNat) (h : 0 < a.n) :
    a.val = a.valUpTo (a.n - 1) + a.digit (a.n - 1) * 2 ^ (64 * (a.n - 1)) := by
  have e : a.valUpTo (a.n - 1 + 1) =
      a.valUpTo (a.n - 1) + a.digit (a.n - 1) * 2 ^ (64 * (a.n - 1)) := by rw [BigNat.valUpTo]
  rw [show a.n - 1 + 1 = a.n by omega] at e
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
      rw [a.usize_toNat] at this; omega
    have hp : (a.usize - 1).toNat = a.n - 1 := by rw [toNat_pred (by rw [a.usize_toNat]; omega), a.usize_toNat]
    have hsz := a.n_mul_32_lt
    have htop : a.digit (a.n - 1) ≠ 0 := by
      rcases ha with h' | h'
      · omega
      · exact h'
    have hg : (a.get (a.usize - 1) (by omega)).toNat = a.digit (a.n - 1) := by rw [BigNat.get_toNat, hp]
    have hL := Nat.lt_log2_self (n := a.digit (a.n - 1))
    have hL1 := Nat.log2_self_le htop
    have hL3 : Nat.log2 (a.digit (a.n - 1)) < 64 := (Nat.log2_lt htop).mpr (a.digit_lt _)
    have hsmall : ((a.get (a.usize - 1) (by omega)).log2).toNat < 2 ^ 32 := by
      rw [UInt64.toNat_log2', hg]; omega
    rw [toNat_add_of_lt_size (by
        rw [shl5_toNat _ (by rw [hp]; omega), toNat_toUSize_of_lt _ hsmall, UInt64.toNat_log2', hg]
        omega),
      shl5_toNat _ (by rw [hp]; omega), toNat_toUSize_of_lt _ hsmall, UInt64.toNat_log2', hg, hp]
    have hv := a.val_top hn
    have hlo := a.valUpTo_lt (a.n - 1)
    have hv0 : a.val ≠ 0 := by
      have : 1 ≤ a.digit (a.n - 1) * 2 ^ (64 * (a.n - 1)) :=
        Nat.mul_pos (Nat.pos_of_ne_zero htop) (Nat.two_pow_pos _)
      omega
    clear hsmall hg
    generalize a.digit (a.n - 1) = top at *
    generalize hX : 2 ^ (64 * (a.n - 1)) = X at hv hlo
    generalize Nat.log2 top = L at *
    apply Nat.le_antisymm
    · refine (Nat.le_log2 hv0).mpr ?_
      rw [Nat.pow_add, show (a.n - 1) * 64 = 64 * (a.n - 1) by omega, hX, hv]
      rw [Nat.mul_comm X]
      exact Nat.le_trans (Nat.mul_le_mul_right X hL1) (Nat.le_add_left _ _)
    · refine Nat.le_of_lt_succ ((Nat.log2_lt hv0).mpr ?_)
      rw [Nat.succ_eq_add_one, show (a.n - 1) * 64 + L + 1 = 64 * (a.n - 1) + (L + 1) by omega,
        Nat.pow_add, hX, hv]
      have h1 : top * X + X ≤ 2 ^ (L + 1) * X := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right X hL
      rw [Nat.mul_comm X]
      omega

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
    have hsucc : (i + 1).toNat = i.toNat + 1 := toNat_succ_of_lt_size (by omega)
    have hx2 : x >>> 1 ≠ 0 := fun h0 => hx' (by
      have := congrArg UInt64.toNat h0; rw [hs] at this; simp at this; omega)
    obtain ⟨r1, r2, r3, r4⟩ := ih hx2 (by
      rw [hs, hsucc, show 64 - (i.toNat + 1) = 64 - i.toNat - 1 by omega]
      have : 2 ^ (64 - i.toNat) = 2 ^ (64 - i.toNat - 1) * 2 := by
        rw [← Nat.pow_succ]; congr 1; omega
      omega) (fun h0 => by rw [hs] at h0; omega)
    rw [hsucc, hs] at *
    refine ⟨by omega, r2, ?_, ?_⟩
    · rw [show (ctz64 (x >>> 1) (i + 1) _).toNat - i.toNat =
          (ctz64 (x >>> 1) (i + 1) _).toNat - (i.toNat + 1) + 1 by omega, ← Nat.testBit_div_two]
      exact r3
    · intro j hj
      rcases j with _ | j
      · simp [Nat.testBit_zero, hb]
      · rw [← Nat.testBit_div_two]; exact r4 j (by omega)
  | case2 x i hi h =>
    have hi32 : i.toNat < 64 := by
      rcases Nat.lt_or_ge i.toNat 64 with h' | h'
      · exact h'
      · exfalso
        rw [show 64 - i.toNat = 0 by omega] at hlt
        simp at hlt; exact hx' (by omega)
    have hb : x.toNat % 2 = 1 := by
      have h1 : ¬ x &&& 1 = 0 := fun h0 => h ⟨by
        have e32 : (64 : USize).toNat = 64 := by
          rcases System.Platform.numBits_eq with e | e <;> simp [USize.toNat_ofNat, e]
        exact USize.lt_iff_toNat_lt.mpr (by omega), h0⟩
      have : (x &&& 1).toNat ≠ 0 := fun h0 => h1 (UInt64.toNat_inj.mp (by rw [h0]; rfl))
      simp [UInt64.toNat_and] at this
      omega
    refine ⟨Nat.le_refl _, hi32, ?_, fun j hj => by omega⟩
    simp [Nat.testBit_zero, hb]


public theorem trailingZerosLoop_spec (a : BigNat) (hv : a.val ≠ 0) (i : USize) (hi)
    (hz : ∀ p, p < i.toNat → a.digit p = 0) :
    a.val.testBit (trailingZerosLoop a i hi).toNat = true ∧
      ∀ j, j < (trailingZerosLoop a i hi).toNat → a.val.testBit j = false := by
  have hsz := a.n_mul_32_lt
  fun_induction trailingZerosLoop a i hi with
  | case1 i hi h hi' x hx ih =>
    have hsucc : (i + 1).toNat = i.toNat + 1 := toNat_succ_of_lt_size (by omega)
    refine ih (fun p hp => ?_)
    rw [hsucc] at hp
    rcases Nat.lt_or_ge p i.toNat with h' | h'
    · exact hz p h'
    · have : p = i.toNat := by omega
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
      rw [toNat_add_of_lt_size (by rw [shl5_toNat _ (by omega)]; omega), shl5_toNat _ (by omega)]
    rw [hr]
    generalize (ctz64 x 0 _).toNat = r at r2 r3 r4 ⊢
    refine ⟨?_, fun j hj => ?_⟩
    · rw [BigNat.testBit_val, show (i.toNat * 64 + r) / 64 = i.toNat by omega,
        show (i.toNat * 64 + r) % 64 = r by omega, ← hxd]
      exact r3
    · rw [BigNat.testBit_val]
      rcases Nat.lt_or_ge (j / 64) i.toNat with h' | h'
      · rw [hz _ h']; exact Nat.zero_testBit _
      · rw [show j / 64 = i.toNat by omega, ← hxd]
        exact r4 _ (by omega)
  | case3 i hi h =>
    exfalso
    have hle := not_lt_toNat h
    rw [a.usize_toNat] at hle
    apply hv
    rw [BigNat.val, BigNat.valUpTo_eq_of_zero a 0 a.n (Nat.zero_le _) (fun p _ hp => hz p (by omega))]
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

/-! ## Memory use of `divMod` -/

public theorem BigNat.n_le_of_lt_two_pow (x : BigNat) (hx : x.IsNorm) (k : Nat)
    (h : x.val < 2 ^ k) : x.n ≤ k / 64 + 1 :=
  x.n_le_of_val_lt hx _ (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))

public theorem BigNat.n_pos_of_val_pos (b : BigNat) (hpos : 0 < b.val) : 0 < b.n := by
  rcases Nat.eq_zero_or_pos b.n with h0 | h0
  · rw [BigNat.val, h0] at hpos; exact absurd hpos (Nat.lt_irrefl 0)
  · exact h0

/-- `bitLen` computes the number of significant bits. -/
public theorem bitLen_spec (b : BigNat) (hb : b.IsNorm) (hpos : 0 < b.val) :
    (bitLen b).toNat = Nat.log2 b.val + 1 := by
  have hn := b.n_pos_of_val_pos hpos
  have hu : b.usize ≠ 0 := fun h => by
    have := b.usize_toNat; rw [h] at this; simp at this; omega
  have e : bitLen b = log2 b + 1 := by
    unfold bitLen log2
    simp only [hu, dite_false]
  have hlt : Nat.log2 b.val < 64 * b.n := (Nat.log2_lt (by omega)).mpr b.val_lt
  have := b.n_mul_32_lt
  rw [e, toNat_succ_of_lt_size (by rw [log2_spec b hb]; omega), log2_spec b hb]

public theorem bitLen_facts (b : BigNat) (hb : b.IsNorm) (hpos : 0 < b.val) :
    1 ≤ (bitLen b).toNat ∧ (bitLen b).toNat ≤ 64 * b.n ∧ b.val < 2 ^ (bitLen b).toNat ∧
      2 ^ ((bitLen b).toNat - 1) ≤ b.val := by
  rw [bitLen_spec b hb hpos]
  have hlt : Nat.log2 b.val < 64 * b.n := (Nat.log2_lt (by omega)).mpr b.val_lt
  refine ⟨by omega, by omega, Nat.lt_log2_self, ?_⟩
  rw [Nat.add_sub_cancel]
  exact Nat.log2_self_le (by omega)

/-- The divisor that `recip` works with: the top `L + 64` bits of `b`. -/
public theorem recip_trunc (b : BigNat) (L : USize) (hb : b.IsNorm) (hpos : 0 < b.val)
    (hL : L.toNat + 64 < USize.size) :
    (if bitLen b > L + 64 then shiftRight b (bitLen b - (L + 64)) else b).IsNorm ∧
      0 < (if bitLen b > L + 64 then shiftRight b (bitLen b - (L + 64)) else b).val ∧
      (if bitLen b > L + 64 then shiftRight b (bitLen b - (L + 64)) else b).val <
        2 ^ (L.toNat + 64) := by
  have e64 : (64 : USize).toNat = 64 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [USize.toNat_ofNat, h]
  have hL64 : (L + 64).toNat = L.toNat + 64 := by rw [toNat_add_of_lt_size (by omega), e64]
  obtain ⟨h1, -, hlt, hge⟩ := bitLen_facts b hb hpos
  split
  · next hgt =>
    have hgt' : L.toNat + 64 < (bitLen b).toNat := by
      have := USize.lt_iff_toNat_lt.mp hgt; omega
    have hs : (bitLen b - (L + 64)).toNat = (bitLen b).toNat - (L.toNat + 64) := by
      rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega)), hL64]
    obtain ⟨hv, hn⟩ := val_shiftRight b (bitLen b - (L + 64))
    rw [hv, hs]
    have e1 : 2 ^ ((bitLen b).toNat - 1) =
        2 ^ ((bitLen b).toNat - (L.toNat + 64)) * 2 ^ (L.toNat + 64 - 1) := by
      rw [← Nat.pow_add]; congr 1; omega
    have e2 : 2 ^ (bitLen b).toNat =
        2 ^ ((bitLen b).toNat - (L.toNat + 64)) * 2 ^ (L.toNat + 64) := by
      rw [← Nat.pow_add]; congr 1; omega
    refine ⟨hn, ?_, ?_⟩
    · apply Nat.div_pos _ (Nat.two_pow_pos _)
      rw [e1] at hge
      exact Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) hge
    · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← e2]
      exact hlt
  · next hgt =>
    have hle : (bitLen b).toNat ≤ L.toNat + 64 := by
      have := not_lt_toNat hgt; omega
    exact ⟨hb, hpos, Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hle)⟩

public theorem usize_size_ge (L : USize) (hB : (L.toNat / 32 + 8) * 8 ≤ maxBytes) :
    2 * L.toNat + 256 < USize.size := by
  have := maxBytes_lt; omega

/-- The Newton step of `recip` does not overshoot: `B (Y E + D) S ≤ T²` for `P = B Y ≤ T`. -/
public theorem newton_step_bound (B Y T P S E D : Nat) (hP : P = B * Y) (hPT : P ≤ T)
    (hTE : E * S = T) (hD : D * S ≤ Y * (T - P)) : B * (Y * E + D) * S ≤ T * T := by
  have h1 : B * (Y * E + D) * S = P * T + B * (D * S) := by
    rw [hP, ← hTE, Nat.mul_add, Nat.add_mul]
    simp only [Nat.mul_assoc]
  have h2 : B * (D * S) ≤ P * (T - P) := by
    refine Nat.le_trans (Nat.mul_le_mul_left B hD) ?_
    rw [hP, Nat.mul_assoc]
    exact Nat.le_refl _
  obtain ⟨Q, rfl⟩ : ∃ Q, T = P + Q := ⟨T - P, by omega⟩
  rw [Nat.add_sub_cancel_left] at h2
  have h3 : (P + Q) * (P + Q) = P * (P + Q) + P * Q + Q * Q := by
    rw [Nat.add_mul, Nat.mul_add Q, Nat.mul_comm Q P]; omega
  rw [h1, h3]
  omega

public theorem shr1_toNat (e : USize) : (e >>> 1).toNat = e.toNat / 2 := by
  have e1 : (1 : USize).toNat % System.Platform.numBits = 1 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  rw [USize.toNat_shiftRight, e1, Nat.shiftRight_eq_div_pow]

public theorem pow2_spec (k : USize) (hfit : (k.toNat / 64 + 2) * 8 ≤ maxBytes) :
    (pow2 k).ok ∧ (pow2 k).get.val = 2 ^ k.toNat ∧ (pow2 k).get.IsNorm ∧
      (pow2 k).get.n ≤ (k.toNat + 1) / 64 + 1 := by
  obtain ⟨v1, n1⟩ := val_one
  have s1 : (ofUInt64 1).n ≤ 1 := (ofUInt64 1).n_le_of_val_lt n1 1 (by rw [v1]; decide)
  have hok : (shiftLeft (ofUInt64 1) k).ok := shiftLeft_ok _ _ (by omega)
  obtain ⟨pv, pn⟩ := val_shiftLeft _ _ hok
  rw [v1, Nat.one_mul] at pv
  refine ⟨hok, pv, pn, ?_⟩
  exact BigNat.n_le_of_lt_two_pow _ pn _ (by rw [pv]; exact Nat.pow_lt_pow_right (by decide) (by omega))

public theorem recip_shift_arith (l h m s : Nat) (hh : h = l / 2 + 1) (hl : 2048 ≤ l)
    (hs : s = m + 2 * h - l) : l - h + s = m + h ∧ m + l + s = (m + h) + (m + h) := by
  omega

public theorem recip_ok : ∀ (l : Nat) (b : BigNat) (L : USize), L.toNat = l → b.IsNorm →
    0 < b.val → (l / 32 + 8) * 8 ≤ maxBytes →
    (recip b L).ok ∧ (recip b L).get.IsNorm ∧ (recip b L).get.val ≤ 2 ^ (l + 1) := by
  intro l
  induction l using Nat.strongRecOn with
  | _ l ih =>
  intro b L hl hb hpos hB
  subst hl
  have hsz := usize_size_ge L hB
  obtain ⟨nb', pb', lb'⟩ := recip_trunc b L hb hpos (by omega)
  rw [recip]
  dsimp only
  generalize (if bitLen b > L + 64 then shiftRight b (bitLen b - (L + 64)) else b) = b' at *
  obtain ⟨m1, -, mlt, mge⟩ := bitLen_facts b' nb' pb'
  have mle : (bitLen b').toNat ≤ L.toNat + 64 := by
    rw [bitLen_spec b' nb' pb']
    exact Nat.succ_le_of_lt ((Nat.log2_lt (by omega)).mpr lb')
  generalize bitLen b' = m at *
  have sb' := BigNat.n_le_of_lt_two_pow _ nb' _ lb'
  have e2048 : (2048 : USize).toNat = 2048 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [USize.toNat_ofNat, h]
  have hmL : (m + L).toNat = m.toNat + L.toNat := toNat_add_of_lt_size (by omega)
  -- `2^(m + L) / b' ≤ 2^(L + 1)` and the like, as `b'` has `m` bits
  have hdiv : ∀ X, 2 ^ (m.toNat - 1) * X ≤ 2 ^ (m.toNat + L.toNat) → X ≤ 2 ^ (L.toNat + 1) := by
    intro X hX
    rw [show m.toNat + L.toNat = (m.toNat - 1) + (L.toNat + 1) by omega, Nat.pow_add] at hX
    exact Nat.le_of_mul_le_mul_left hX (Nat.two_pow_pos _)
  split
  · next hL =>
    have hl : L.toNat < 2048 := by have := USize.lt_iff_toNat_lt.mp hL; rwa [e2048] at this
    simp only [Res.bind_ok, Res.bind_get, Res.pure_ok, Res.pure_get, and_true]
    obtain ⟨hok1, pv, pn, ps⟩ := pow2_spec (m + L) (by rw [hmL]; omega)
    rw [hmL] at pv ps
    have hok2 := divModBasecase_ok (pow2 (m + L)).get b' (by omega)
    obtain ⟨qv, -, qn, -⟩ := divModBasecase_spec _ b' pn nb' hok2
    refine ⟨⟨hok1, hok2⟩, qn, ?_⟩
    rw [qv, pv]
    apply hdiv
    exact Nat.le_trans (Nat.mul_le_mul_right _ mge) (Nat.mul_div_le _ _)
  · next hL =>
    have hl : 2048 ≤ L.toNat := by have := not_lt_toNat hL; rwa [e2048] at this
    have hh : (L >>> 1 + 1).toNat = L.toNat / 2 + 1 := by
      rw [toNat_succ_of_lt_size (by rw [shr1_toNat]; omega), shr1_toNat]
    generalize L >>> 1 + 1 = H at *
    obtain ⟨okY, nY, lY⟩ := ih H.toNat (by omega) b' H rfl nb' pb' (by omega)
    simp only [Res.bind_ok, Res.bind_get]
    generalize (recip b' H).get = y at *
    have sy := BigNat.n_le_of_lt_two_pow _ nY (H.toNat + 2)
      (Nat.lt_of_le_of_lt lY (Nat.pow_lt_pow_right (by decide) (by omega)))
    -- `t = 2^(m + H)`
    have hmH : (m + H).toNat = m.toNat + H.toNat := toNat_add_of_lt_size (by omega)
    obtain ⟨okT, tv, tn, ts⟩ := pow2_spec (m + H) (by rw [hmH]; omega)
    rw [hmH] at tv ts
    generalize (pow2 (m + H)).get = t at *
    -- `p = b' y`
    have okP := mul_ok b' y nb' nY (by omega)
    obtain ⟨pv, pn⟩ := val_mul b' y nb' nY okP
    generalize (mul b' y).get = p at *
    -- `base = y 2^(L - H)`
    have hLH : (L - H).toNat = L.toNat - H.toNat :=
      USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega))
    have okB := shiftLeft_ok y (L - H) (by rw [hLH]; omega)
    obtain ⟨basev, basen⟩ := val_shiftLeft y (L - H) okB
    rw [hLH] at basev
    generalize (shiftLeft y (L - H)).get = base at *
    have hbase : base.val ≤ 2 ^ (L.toNat + 1) := by
      rw [basev, show L.toNat + 1 = (H.toNat + 1) + (L.toNat - H.toNat) by omega, Nat.pow_add]
      exact Nat.mul_le_mul_right _ lY
    have sbase := BigNat.n_le_of_lt_two_pow _ basen (L.toNat + 2)
      (Nat.lt_of_le_of_lt hbase (Nat.pow_lt_pow_right (by decide) (by omega)))
    -- the shift `sh = m + 2 H - L`
    have h2H : (2 * H).toNat = 2 * H.toNat := by
      rw [USize.toNat_mul, two_usize_toNat, ← USize.size_eq_two_pow, Nat.mod_eq_of_lt (by omega)]
    have hsh : (m + 2 * H - L).toNat = m.toNat + 2 * H.toNat - L.toNat := by
      have e : (m + 2 * H).toNat = m.toNat + 2 * H.toNat := by
        rw [toNat_add_of_lt_size (by rw [h2H]; omega), h2H]
      rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by rw [e]; omega)), e]
    generalize m + 2 * H - L = sh at *
    obtain ⟨e1, e2⟩ := recip_shift_arith L.toNat H.toNat m.toNat sh.toNat hh hl hsh
    have hES : 2 ^ (L.toNat - H.toNat) * 2 ^ sh.toNat = 2 ^ (m.toNat + H.toNat) := by
      rw [← Nat.pow_add, e1]
    have hTT : 2 ^ (m.toNat + L.toNat) * 2 ^ sh.toNat =
        2 ^ (m.toNat + H.toNat) * 2 ^ (m.toNat + H.toNat) := by
      rw [← Nat.pow_add, ← Nat.pow_add, e2]
    split
    · next hc =>
      simp only [Res.bind_ok, Res.bind_get]
      have hpt : p.val ≤ t.val := Nat.not_lt.mp fun h => by
        rw [cmp_spec p t pn tn, Nat.compare_eq_gt.mpr h] at hc; simp at hc
      obtain ⟨tpv, tpn⟩ := val_sub t p tn pn
      have stp := BigNat.n_le_of_lt_two_pow _ tpn (m.toNat + H.toNat + 1) (by
        rw [tpv, tv]
        exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) (by omega)))
      have okM := mul_ok y (sub t p) nY tpn (by omega)
      obtain ⟨mv, -⟩ := val_mul _ _ nY tpn okM
      obtain ⟨dv, dn⟩ := val_shiftRight (mul y (sub t p)).get sh
      have hdS : (shiftRight (mul y (sub t p)).get sh).val * 2 ^ sh.toNat ≤
          y.val * (t.val - p.val) := by
        rw [dv, mv, tpv]; exact Nat.div_mul_le_self _ _
      generalize shiftRight (mul y (sub t p)).get sh = d at *
      have hdle : d.val ≤ y.val * 2 ^ (L.toNat - H.toNat) := by
        refine Nat.le_of_mul_le_mul_right (Nat.le_trans hdS ?_) (Nat.two_pow_pos sh.toNat)
        rw [Nat.mul_assoc, hES, ← tv]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have hd : d.val ≤ 2 ^ (L.toNat + 1) := by
        rw [show L.toNat + 1 = (H.toNat + 1) + (L.toNat - H.toNat) by omega, Nat.pow_add]
        exact Nat.le_trans hdle (Nat.mul_le_mul_right _ lY)
      have sd := BigNat.n_le_of_lt_two_pow _ dn (L.toNat + 2)
        (Nat.lt_of_le_of_lt hd (Nat.pow_lt_pow_right (by decide) (by omega)))
      have okA := add_ok base d (by omega)
      obtain ⟨av, an⟩ := val_add base d okA
      refine ⟨⟨okY, okT, okP, okB, okM, okA⟩, an, ?_⟩
      rw [av]
      apply hdiv
      have key := newton_step_bound b'.val y.val t.val p.val (2 ^ sh.toNat)
        (2 ^ (L.toNat - H.toNat)) d.val pv hpt (by rw [hES, tv]) hdS
      rw [← basev] at key
      have : b'.val * (base.val + d.val) ≤ 2 ^ (m.toNat + L.toNat) :=
        Nat.le_of_mul_le_mul_right (by rw [hTT, ← tv]; exact key) (Nat.two_pow_pos sh.toNat)
      exact Nat.le_trans (Nat.mul_le_mul_right _ mge) this
    · next hc =>
      simp only [Res.bind_ok, Res.bind_get]
      have htp : t.val < p.val := by
        have : (cmp p t == .gt) = true := by simpa using hc
        exact (cmp_gt_iff p t pn tn).mp this
      obtain ⟨ptv, ptn⟩ := val_sub p t pn tn
      have hp : p.val < 2 ^ (m.toNat + H.toNat + 1) := by
        rw [pv, Nat.add_assoc, Nat.pow_add]
        exact Nat.mul_lt_mul_of_lt_of_le mlt lY (Nat.two_pow_pos _)
      have spt := BigNat.n_le_of_lt_two_pow _ ptn (m.toNat + H.toNat + 1)
        (by rw [ptv]; exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hp)
      have okM := mul_ok y (sub p t) nY ptn (by omega)
      refine ⟨⟨okY, okT, okP, okB, okM, trivial⟩, ?_⟩
      simp only [Res.pure_get]
      split
      · exact ⟨BigNat.isNorm_empty, by rw [BigNat.val_empty]; exact Nat.zero_le _⟩
      · obtain ⟨sv, sn⟩ := val_sub base _ basen (val_shiftRight _ _).2
        exact ⟨sn, by rw [sv]; omega⟩

public theorem maxBytes_lt' : maxBytes * 8 + 24576 < USize.size := by
  have : USize.size = 2 ^ System.Platform.numBits := rfl
  rcases System.Platform.numBits_eq with h | h <;> simp [maxBytes, this, h]

public theorem divModNewton_ok (a b : BigNat) (ha : a.IsNorm) (hb : b.IsNorm) (hbpos : 0 < b.val)
    (hmn : (bitLen b).toNat + 24576 ≤ (bitLen a).toNat) (hfit : (2 * a.n + 8) * 8 ≤ maxBytes) :
    (divModNewton a b).ok := by
  have hapos : 0 < a.val := by
    rcases Nat.eq_zero_or_pos a.val with h | h
    · have : a.n = 0 := a.n_le_of_val_lt ha 0 (by rw [h]; decide) |> Nat.le_zero.mp
      rw [bitLen_eq_zero a this] at hmn
      simp at hmn
    · exact h
  obtain ⟨-, nle, nlt, -⟩ := bitLen_facts a ha hapos
  have hsz := maxBytes_lt'
  have := a.n_le
  unfold divModNewton
  simp only [Res.bind_ok]
  generalize bitLen b = m at *
  generalize bitLen a = n at *
  have hL : (n - m + 1).toNat = n.toNat - m.toNat + 1 := by
    rw [toNat_succ_of_lt_size (by
        rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega))]; omega),
      USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega))]
  generalize n - m + 1 = L at *
  obtain ⟨okX, xn, xl⟩ := recip_ok L.toNat b L rfl hb hbpos (by omega)
  generalize (recip b L).get = x at *
  have sx := BigNat.n_le_of_lt_two_pow x xn (L.toNat + 2)
    (Nat.lt_of_le_of_lt xl (Nat.pow_lt_pow_right (by decide) (by omega)))
  have e64 : (64 : USize).toNat = 64 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [USize.toNat_ofNat, h]
  have hL64 : (L + 64).toNat = L.toNat + 64 := by rw [toNat_add_of_lt_size (by omega), e64]
  have hs : (if n > L + 64 then n - (L + 64) else 0).toNat ≤ n.toNat ∧
      n.toNat - (if n > L + 64 then n - (L + 64) else 0).toNat ≤ L.toNat + 64 := by
    split
    · next hgt =>
      have := USize.lt_iff_toNat_lt.mp hgt
      rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega))]
      omega
    · next hgt =>
      have := not_lt_toNat hgt
      simp only [USize.toNat_zero]
      omega
  generalize (if n > L + 64 then n - (L + 64) else 0) = s at *
  obtain ⟨sav, san⟩ := val_shiftRight a s
  have ssa := BigNat.n_le_of_lt_two_pow _ san (L.toNat + 64) (by
    rw [sav, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
    exact Nat.lt_of_lt_of_le nlt (Nat.pow_le_pow_right (by decide) (by omega)))
  have okM := mul_ok (shiftRight a s) x san xn (by omega)
  exact ⟨okX, okM, newtonFinish_ok a b _ ha hb (val_shiftRight _ _).2 (by omega) hbpos⟩

/-- `divMod` does not run out of memory if twice the dividend fits into `maxBytes`. -/
public theorem divMod_ok (a b : BigNat) (ha : a.IsNorm) (hb : b.IsNorm)
    (hfit : (2 * a.n + 8) * 8 ≤ maxBytes) : (divMod a b).ok := by
  unfold divMod
  dsimp only
  split
  · next h =>
    have hbpos := pos_of_newton b hb h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨-, mle, -, -⟩ := bitLen_facts b hb hbpos
    have := b.n_le
    have := maxBytes_lt'
    have e : (bitLen b + 24576).toNat = (bitLen b).toNat + 24576 := by
      have e2 : (24576 : USize).toNat = 24576 := by
        rcases System.Platform.numBits_eq with h | h <;> simp [USize.toNat_ofNat, h]
      rw [toNat_add_of_lt_size (by rw [e2]; omega), e2]
    have := USize.le_iff_toNat_le.mp h.2
    exact divModNewton_ok a b ha hb hbpos (by omega) hfit
  · exact divModBasecase_ok a b (by omega)

end Lean.Runtime.Big
