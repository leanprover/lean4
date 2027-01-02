module

public import Verif.Init.Data.Nat.Big.Ntt.Primes
public import Verif.Init.Data.Nat.Big.Ntt.Poly

/-! The coefficients of a window of words. -/

namespace Lean.Runtime.Big

open BigNat

/-- The digits of a window: the value divided by `2^(64 w)` modulo `2^64`. -/
public theorem valFrom_div_mod (x : BigNat) (q : Nat) : ∀ n w,
    x.valFrom q n / 2 ^ (64 * w) % 2 ^ 64 = if w < n then x.digit (q + w) else 0 := by
  intro n
  induction n with
  | zero => intro w; simp [BigNat.valFrom]
  | succ n ih =>
    intro w
    have hV := x.valFrom_lt q n
    have hd := x.digit_lt (q + n)
    rw [BigNat.valFrom]
    rcases Nat.lt_trichotomy w n with h | h | h
    · rw [ite_eq_left (by lia), ← ite_eq_left h (c := w < n) (t := x.digit (q + w)) (e := 0), ← ih w]
      have e : 2 ^ (64 * n) = 2 ^ (64 * w) * 2 ^ 64 * 2 ^ (64 * (n - w - 1)) := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; lia
      rw [e, show x.digit (q + n) * (2 ^ (64 * w) * 2 ^ 64 * 2 ^ (64 * (n - w - 1))) =
        2 ^ (64 * w) * (2 ^ 64 * (x.digit (q + n) * 2 ^ (64 * (n - w - 1)))) by
          simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm],
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_left]
    · subst h
      rw [ite_eq_left (by lia), Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hV,
        Nat.zero_add, Nat.mod_eq_of_lt hd]
    · rw [ite_eq_right (by lia)]
      have : x.valFrom q n + x.digit (q + n) * 2 ^ (64 * n) < 2 ^ (64 * w) := by
        have := x.valFrom_lt q (n + 1)
        rw [BigNat.valFrom] at this
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by lia))
      rw [Nat.div_eq_of_lt this]

/-- The 64-bit window at bit `s < 64` of `a + 2^64 b`. -/
public theorem win_nat (a b s : Nat) (ha : a < 2 ^ 64) (hs : s < 64) :
    (a + 2 ^ 64 * b) / 2 ^ s % 2 ^ 64 = a / 2 ^ s + b % 2 ^ s * 2 ^ (64 - s) := by
  have hEF : 2 ^ 64 = 2 ^ s * 2 ^ (64 - s) := by rw [← Nat.pow_add]; congr 1; lia
  have hq : a / 2 ^ s < 2 ^ (64 - s) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← hEF]; exact ha
  have hb := Nat.div_add_mod b (2 ^ s)
  have hbl := Nat.mod_lt b (Nat.two_pow_pos s)
  rw [hEF, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
  rw [← hEF]
  have e : a / 2 ^ s + 2 ^ (64 - s) * b = (a / 2 ^ s + b % 2 ^ s * 2 ^ (64 - s)) + 2 ^ 64 * (b / 2 ^ s) := by
    rw [hEF]
    generalize 2 ^ (64 - s) = F at *
    generalize 2 ^ s = E at *
    rw [← hb]; grind
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  have : b % 2 ^ s * 2 ^ (64 - s) ≤ (2 ^ s - 1) * 2 ^ (64 - s) := Nat.mul_le_mul_right _ (by lia)
  rw [Nat.sub_mul, Nat.one_mul, ← hEF] at this
  have := Nat.two_pow_pos (64 - s)
  have : 2 ^ (64 - s) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by lia)
  lia

/-- The word `(x0 >>> s) ||| (x1 <<< (64 - s))`, with no shift by `64`. -/
public theorem win_word (x0 x1 sh : UInt64) (hs : sh.toNat < 64) :
    ((x0 >>> sh) ||| ((x1 <<< 1) <<< (63 - sh))).toNat =
      (x0.toNat + 2 ^ 64 * x1.toNat) / 2 ^ sh.toNat % 2 ^ 64 := by
  rw [win_nat _ _ _ x0.toNat_lt hs]
  have h63 : (63 - sh).toNat = 63 - sh.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; lia))]; simp
  have hl : ((x1 <<< 1) <<< (63 - sh)).toNat = x1.toNat % 2 ^ sh.toNat * 2 ^ (64 - sh.toNat) := by
    simp only [UInt64.toNat_shiftLeft, h63, Nat.shiftLeft_eq, show (1 : UInt64).toNat % 64 = 1 by rfl,
      show (63 - sh.toNat) % 64 = 63 - sh.toNat by lia, Nat.pow_one]
    have e2 : 2 * 2 ^ (63 - sh.toNat) = 2 ^ (64 - sh.toNat) := by
      rw [← Nat.pow_succ']; congr 1; lia
    rw [Nat.mod_mul_mod, Nat.mul_assoc, e2]
    have hEF : 2 ^ 64 = 2 ^ sh.toNat * 2 ^ (64 - sh.toNat) := by rw [← Nat.pow_add]; congr 1; lia
    rw [hEF, Nat.mul_mod_mul_right]
  have hr : (x0 >>> sh).toNat = x0.toNat / 2 ^ sh.toNat := by
    simp only [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, show sh.toNat % 64 = sh.toNat by lia]
  have hq : x0.toNat / 2 ^ sh.toNat < 2 ^ (64 - sh.toNat) := by
    have hEF : 2 ^ 64 = 2 ^ sh.toNat * 2 ^ (64 - sh.toNat) := by rw [← Nat.pow_add]; congr 1; lia
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← hEF]; exact x0.toNat_lt
  rw [UInt64.toNat_or, hr, hl, Nat.or_comm, ByteArray.or_shift_eq_add _ _ _ hq, Nat.add_comm]

public theorem lowBits_toNat (x b : UInt64) (hb0 : 0 < b.toNat) (hb : b.toNat ≤ 64) :
    (lowBits x b).toNat = x.toNat % 2 ^ b.toNat := by
  have h64 : (64 - b).toNat = 64 - b.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; lia))]; simp
  have hm : ((0 - 1 : UInt64) >>> (64 - b)).toNat = 2 ^ b.toNat - 1 := by
    simp only [UInt64.toNat_shiftRight, h64, show (64 - b.toNat) % 64 = 64 - b.toNat by lia,
      Nat.shiftRight_eq_div_pow]
    rw [show (0 - 1 : UInt64).toNat = 2 ^ 64 - 1 by decide]
    have hEF : 2 ^ 64 = 2 ^ b.toNat * 2 ^ (64 - b.toNat) := by rw [← Nat.pow_add]; congr 1; lia
    rw [hEF]
    have := Nat.two_pow_pos (64 - b.toNat)
    have := Nat.two_pow_pos b.toNat
    apply Nat.div_eq_of_lt_le
    · rw [Nat.sub_mul, Nat.one_mul]
      have : 2 ^ (64 - b.toNat) ≤ 2 ^ b.toNat * 2 ^ (64 - b.toNat) := Nat.le_mul_of_pos_left _ (by lia)
      lia
    · rw [Nat.sub_add_cancel (by lia)]; lia
  simp only [lowBits, UInt64.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]

end Lean.Runtime.Big

namespace Lean.Runtime.Big

open BigNat

public theorem wordAt_toNat (x : BigNat) (xo nx : USize) (hx) (w : USize) :
    (wordAt x xo nx hx w).toNat = x.valFrom xo.toNat nx.toNat / 2 ^ (64 * w.toNat) % 2 ^ 64 := by
  rw [valFrom_div_mod]
  simp only [wordAt]
  split
  · next h =>
    have := USize.lt_iff_toNat_lt.mp h
    rw [get_toNat, ite_eq_left this, toNat_add_of_lt_size (by have := x.n_lt_size'; lia)]
  · next h =>
    rw [ite_eq_right (fun h' => h (USize.lt_iff_toNat_lt.mpr h'))]; rfl

public theorem div_pow_add (X a b : Nat) : X / 2 ^ (a + b) = X / 2 ^ a / 2 ^ b := by
  rw [Nat.pow_add, Nat.div_div_eq_div_mul]

/-- The window of 64 bits at bit `64 w + s` from two consecutive words. -/
public theorem win_val (X w s : Nat) (hs : s < 64) :
    (X / 2 ^ (64 * w) % 2 ^ 64 + 2 ^ 64 * (X / 2 ^ (64 * (w + 1)) % 2 ^ 64)) / 2 ^ s % 2 ^ 64 =
      X / 2 ^ (64 * w + s) % 2 ^ 64 := by
  rw [show 64 * (w + 1) = 64 * w + 64 by lia, div_pow_add X (64 * w) 64, div_pow_add X (64 * w) s]
  generalize X / 2 ^ (64 * w) = Y
  have e : Y % 2 ^ 64 + 2 ^ 64 * (Y / 2 ^ 64 % 2 ^ 64) = Y % 2 ^ 128 := by
    rw [show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 by rfl, Nat.mod_mul]
  rw [e]
  have h2 : 2 ^ 128 = 2 ^ s * (2 ^ (64 - s) * 2 ^ 64) := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; lia
  rw [h2, Nat.mod_mul_right_div_self, Nat.mod_mul_left_mod]

section
variable {p pinv : UInt64} (hP : NttPrime p pinv) [NeZero p.toNat]
include hP
set_option linter.unusedSectionVars false

public theorem coeffAt_spec (x : BigNat) (xo nx : USize) (hx) (bits : UInt64) (pos : USize)
    (hb0 : 0 < bits.toNat) (hb : bits.toNat ≤ 124) (hp60 : 2 ^ 60 ≤ p.toNat) :
    (coeffAt p pinv x xo nx hx bits pos).toNat < 2 * p.toNat ∧
      fp p.toNat (coeffAt p pinv x xo nx hx bits pos).toNat =
        mv p pinv (x.valFrom xo.toNat nx.toNat / 2 ^ pos.toNat % 2 ^ bits.toNat) := by
  have hw := shiftRight5_toNat pos
  have hsh := and31_toNat pos
  have hw1 : (pos >>> 6 + 1).toNat = pos.toNat / 64 + 1 := by
    rw [toNat_succ_of_lt_size (by rw [hw]; have := USize.toNat_lt_size pos; have := USize.le_size; lia), hw]
  have hw2 : (pos >>> 6 + 2).toNat = pos.toNat / 64 + 2 := by
    rw [USize.toNat_add, hw]
    have h2 : (2 : USize).toNat = 2 := by simp
    rw [h2]; have := USize.toNat_lt_size pos
    rw [Nat.mod_eq_of_lt (by rw [← USize.size_eq_two_pow]; have := USize.le_size; lia)]
  have hwa : ∀ w, (wordAt x xo nx hx w).toNat = x.valFrom xo.toNat nx.toNat / 2 ^ (64 * w.toNat) % 2 ^ 64 :=
    fun w => wordAt_toNat x xo nx hx w
  generalize x.valFrom xo.toNat nx.toNat = X at *
  have hpos : pos.toNat = 64 * (pos.toNat / 64) + pos.toNat % 64 := by lia
  have hlo : ((wordAt x xo nx hx (pos >>> 6) >>> (pos &&& 63).toUInt64) |||
      ((wordAt x xo nx hx (pos >>> 6 + 1) <<< 1) <<< (63 - (pos &&& 63).toUInt64))).toNat =
      X / 2 ^ pos.toNat % 2 ^ 64 := by
    rw [win_word _ _ _ (by rw [hsh]; lia), hwa, hwa, hw, hw1, hsh,
      win_val _ _ _ (by lia), ← hpos]
  have hp := hP.lt
  simp only [coeffAt]
  split
  · next hb64 =>
    have hb64' : bits.toNat ≤ 64 := UInt64.le_iff_toNat_le.mp hb64
    have hl := lowBits_toNat ((wordAt x xo nx hx (pos >>> 6) >>> (pos &&& 63).toUInt64) |||
      ((wordAt x xo nx hx (pos >>> 6 + 1) <<< 1) <<< (63 - (pos &&& 63).toUInt64))) bits hb0 hb64'
    rw [hlo, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hb64')] at hl
    refine ⟨hP.redc_lt _ _ (by simp; lia), ?_⟩
    rw [hP.mv_redc _ _ (by simp; lia), hl]; simp
  · next hb64 =>
    have hb64' : 64 < bits.toNat := by
      have := fun h => hb64 (UInt64.le_iff_toNat_le.mpr h); simp at this; lia
    have hmid : ((wordAt x xo nx hx (pos >>> 6 + 1) >>> (pos &&& 63).toUInt64) |||
        ((wordAt x xo nx hx (pos >>> 6 + 2) <<< 1) <<< (63 - (pos &&& 63).toUInt64))).toNat =
        X / 2 ^ (pos.toNat + 64) % 2 ^ 64 := by
      rw [win_word _ _ _ (by rw [hsh]; lia), hwa, hwa, hw1, hw2, hsh,
        show pos.toNat / 64 + 2 = pos.toNat / 64 + 1 + 1 by lia, win_val _ _ _ (by lia),
        show 64 * (pos.toNat / 64 + 1) + pos.toNat % 64 = pos.toNat + 64 by lia]
    have hb' : (bits - 64).toNat = bits.toNat - 64 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; lia))]; simp
    have hl := lowBits_toNat ((wordAt x xo nx hx (pos >>> 6 + 1) >>> (pos &&& 63).toUInt64) |||
      ((wordAt x xo nx hx (pos >>> 6 + 2) <<< 1) <<< (63 - (pos &&& 63).toUInt64))) (bits - 64)
      (by rw [hb']; lia) (by rw [hb']; lia)
    rw [hmid, hb', Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by lia))] at hl
    have hhi : (X / 2 ^ (pos.toNat + 64)) % 2 ^ (bits.toNat - 64) < 2 ^ 60 :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) (by lia))
    refine ⟨hP.redc_lt _ _ (by rw [hl]; lia), ?_⟩
    rw [hP.mv_redc _ _ (by rw [hl]; lia), hl, hlo, div_pow_add]
    congr 1
    generalize X / 2 ^ pos.toNat = Z
    rw [show 2 ^ bits.toNat = 2 ^ 64 * 2 ^ (bits.toNat - 64) by rw [← Nat.pow_add]; congr 1; lia,
      Nat.mod_mul]
    lia

end

end Lean.Runtime.Big

namespace Lean.Runtime.Big

open BigNat

/-- The coefficients of `X` of `b` bits as residues `c 2^-64`, `cnt` of them. -/
@[expose] public def cfv (p pinv : UInt64) [NeZero p.toNat] (X b cnt : Nat) (u : Nat) : Fin p.toNat :=
  if u < cnt then mv p pinv (X / 2 ^ (b * u) % 2 ^ b) else 0

/-- The state of the split after `i` coefficients `A`. -/
@[expose] public def splitS {q : Nat} [NeZero q] (A : Nat → Fin q) (half i : Nat) (y : Nat) : Fin q :=
  if y < half then (if y < i then A y else 0) + (if y + half < i then A (y + half) else 0)
  else (if y - half < i then A (y - half) else 0) - (if y < i then A y else 0)

section
variable {p pinv : UInt64} (hP : NttPrime p pinv) [NeZero p.toNat]
include hP
set_option linter.unusedSectionVars false

public theorem NttPrime.subpp (o c : UInt64) (ho : o.toNat < 2 * p.toNat) (hc : c.toNat < 2 * p.toNat) :
    (o - c + p + p).toNat < 4 * p.toNat ∧
      fp p.toNat (o - c + p + p).toNat = fp p.toNat o.toNat - fp p.toNat c.toNat := by
  have hlt := hP.lt
  have e : (o - c + p + p).toNat = o.toNat + 2 * p.toNat - c.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_sub]; lia
  refine ⟨by lia, ?_⟩
  rw [e, fp_sub _ _ (by lia), show o.toNat + 2 * p.toNat = o.toNat + 2 * p.toNat by rfl,
    show 2 * p.toNat = p.toNat + p.toNat by lia, ← Nat.add_assoc, fp_add, fp_add, fp_self]; grind

public theorem NttPrime.addpp (o c : UInt64) (ho : o.toNat < 2 * p.toNat) (hc : c.toNat < 2 * p.toNat) :
    (o + c).toNat < 4 * p.toNat ∧ fp p.toNat (o + c).toNat = fp p.toNat o.toNat + fp p.toNat c.toNat := by
  have hlt := hP.lt
  have e : (o + c).toNat = o.toNat + c.toNat := by rw [UInt64.toNat_add]; lia
  exact ⟨by lia, by rw [e, fp_add]⟩

public theorem splitStep_sem (c : UInt64) (hc : c.toNat < 2 * p.toNat) (A : Nat → Fin p.toNat)
    (out : BigNat) (half i : USize) (hout hi) (hcA : fp p.toNat c.toNat = A i.toNat)
    (hn : out.n = half.toNat + half.toNat)
    (hS : Sem p.toNat (4 * p.toNat) out (splitS A half.toNat i.toNat))
    (hB : ∀ y, y < half.toNat → i.toNat ≤ y + half.toNat → out.digit y < 2 * p.toNat) :
    Sem p.toNat (4 * p.toNat) (splitStep p c out half i hout hi) (splitS A half.toNat (i.toNat + 1)) ∧
      ∀ y, y < half.toNat → i.toNat + 1 ≤ y + half.toNat →
        (splitStep p c out half i hout hi).digit y < 2 * p.toNat := by
  have hlt := hP.lt
  simp only [splitStep]
  split
  · next hl =>
    have hl := USize.lt_iff_toNat_lt.mp hl
    have e : (i + half).toNat = i.toNat + half.toNat := out.toNat_add_le (by lia)
    have hS2 := (hS.set i (by lia) c (A i.toNat) (by lia) hcA).set (i + half) (by simp only [n_set]; lia)
      c (A i.toNat) (by lia) hcA
    refine ⟨hS2.congr fun y hy => ?_, fun y hy hy2 => ?_⟩
    · simp only [n_set] at hy
      simp only [upd, splitS, e]
      by_cases y0 : y = i.toNat
      · subst y0; simp only [ite_true, hl]; grind
      by_cases y1 : y = i.toNat + half.toNat
      · subst y1; simp only [ite_true]; grind
      simp only [y0, y1, ite_false]
      by_cases hy3 : y < half.toNat <;> simp only [hy3, ite_true, ite_false]
      · grind
      · grind
    · rw [digit_set, digit_set]
      split
      · lia
      split
      · lia
      exact hB y hy (by lia)
  · next hl =>
    have hl := not_lt_toNat hl
    have e : (i - half).toNat = i.toNat - half.toNat :=
      USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr hl)
    have ho := hB (i.toNat - half.toNat) (by lia) (by lia)
    have hov : fp p.toNat (out.digit (i.toNat - half.toNat)) = A (i.toNat - half.toNat) := by
      have := (hS (i.toNat - half.toNat) (by lia)).2
      rw [this]; simp only [splitS, show i.toNat - half.toNat < half.toNat by lia, ite_true,
        show i.toNat - half.toNat < i.toNat by lia, show ¬ (i.toNat - half.toNat + half.toNat < i.toNat) by lia,
        ite_false]; grind
    have hg : (out.get (i - half) (by lia)).toNat = out.digit (i.toNat - half.toNat) := by rw [get_toNat, e]
    have a1 := hP.addpp (out.get (i - half) (by lia)) c (by rw [hg]; exact ho) hc
    have a2 := hP.subpp (out.get (i - half) (by lia)) c (by rw [hg]; exact ho) hc
    rw [hg, hov, hcA] at a1 a2
    have hS2 := (hS.set (i - half) (by lia) _ _ a1.1 a1.2).set i (by simp only [n_set]; lia) _ _ a2.1 a2.2
    refine ⟨hS2.congr fun y hy => ?_, fun y hy hy2 => ?_⟩
    · simp only [n_set] at hy
      simp only [upd, splitS, e]
      by_cases y0 : y = i.toNat
      · subst y0
        simp only [ite_true, show ¬ i.toNat < half.toNat by lia, ite_false,
          show i.toNat - half.toNat < i.toNat + 1 by lia, show i.toNat < i.toNat + 1 by lia]
      by_cases y1 : y = i.toNat - half.toNat
      · subst y1
        simp only [ite_true, show i.toNat - half.toNat < half.toNat by lia,
          show i.toNat - half.toNat < i.toNat + 1 by lia,
          show i.toNat - half.toNat + half.toNat = i.toNat by lia, y0, ite_false,
          show i.toNat < i.toNat + 1 by lia]
      simp only [y0, y1, ite_false]
      grind
    · rw [digit_set, digit_set]
      split
      · lia
      split
      · lia
      exact hB y hy (by lia)

public theorem splitLoop_spec (x : BigNat) (xo nx : USize) (hx) (bits : UInt64) (bw cnt half : USize)
    (hb0 : 0 < bits.toNat) (hb : bits.toNat ≤ 124) (hp60 : 2 ^ 60 ≤ p.toNat) (hbw : bw.toNat = bits.toNat)
    (hcnt : cnt.toNat ≤ half.toNat + half.toNat) (hsz : cnt.toNat * bw.toNat < USize.size)
    (out : BigNat) (hout) (i pos : USize) :
    out.n = half.toNat + half.toNat → pos.toNat = bw.toNat * i.toNat → i.toNat ≤ cnt.toNat →
    Sem p.toNat (4 * p.toNat) out
      (splitS (cfv p pinv (x.valFrom xo.toNat nx.toNat) bits.toNat cnt.toNat) half.toNat i.toNat) →
    (∀ y, y < half.toNat → i.toNat ≤ y + half.toNat → out.digit y < 2 * p.toNat) →
    Sem p.toNat (4 * p.toNat) (splitLoop p pinv x xo nx hx bits bw cnt half out hout i pos)
      (splitS (cfv p pinv (x.valFrom xo.toNat nx.toNat) bits.toNat cnt.toNat) half.toNat cnt.toNat) := by
  fun_induction splitLoop p pinv x xo nx hx bits bw cnt half out hout i pos with
  | case1 out hout i pos h e h2 ih =>
    intro hn hpos hi hS hB
    have hi1 : (i + 1).toNat = i.toNat + 1 := toNat_succ_of_lt h.1
    have hic := USize.lt_iff_toNat_lt.mp h.1
    have hpos1 : (pos + bw).toNat = bw.toNat * (i.toNat + 1) := by
      rw [USize.toNat_add, hpos, Nat.mod_eq_of_lt (by
        rw [← USize.size_eq_two_pow]
        have : bw.toNat * (i.toNat + 1) ≤ cnt.toNat * bw.toNat := by
          rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by lia)
        rw [Nat.mul_succ] at this; lia)]
      rw [Nat.mul_succ]
    have hc := coeffAt_spec hP x xo nx hx bits pos hb0 hb hp60
    rw [hpos, hbw] at hc
    have hcv : mv p pinv (x.valFrom xo.toNat nx.toNat / 2 ^ (bits.toNat * i.toNat) % 2 ^ bits.toNat) =
        cfv p pinv (x.valFrom xo.toNat nx.toNat) bits.toNat cnt.toNat i.toNat := by
      simp only [cfv, hic, ite_true]
    rw [hcv] at hc
    have hst := splitStep_sem hP _ hc.1 _ out half i hout h2 hc.2 hn hS hB
    rw [← hi1] at hst
    exact ih (by simp only [n_splitStep]; exact hn) (by rw [hpos1, hi1]) (by rw [hi1]; lia) hst.1 hst.2
  | case2 out hout i pos h =>
    intro hn hpos hi hS hB
    have : i.toNat = cnt.toNat := by
      rcases Nat.lt_or_ge i.toNat cnt.toNat with h' | h'
      · exfalso; apply h
        refine ⟨USize.lt_iff_toNat_lt.mpr h', USize.lt_iff_toNat_lt.mpr ?_⟩
        rw [toNat_add_of_lt_size (by have := out.n_lt_size'; lia)]; lia
      · lia
    rw [this] at hS; exact hS

end

end Lean.Runtime.Big
