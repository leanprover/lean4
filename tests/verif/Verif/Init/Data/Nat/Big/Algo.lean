module

import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Extra
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
public import Verif.Init.Data.Nat.Big.Bits

/-! Correctness of `pow`, `gcd` and `powMod`. -/

namespace Nat.Big

/-! ## Powers -/


public theorem and1_iff (e : USize) : (e &&& 1 == 1) = true ↔ e.toNat % 2 = 1 := by
  have e1 : (1 : USize).toNat = 1 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [USize.toNat_ofNat, h]
  have h2 : (e &&& 1).toNat = e.toNat % 2 := by
    rw [USize.toNat_and, e1, show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  constructor
  · intro h
    have := congrArg USize.toNat (beq_iff_eq.mp h)
    rw [h2, e1] at this; exact this
  · intro h
    apply beq_iff_eq.mpr
    apply USize.toNat_inj.mp
    rw [h2, e1, h]

public theorem powAcc_spec (base acc : BigNat) (e : USize) (hb : base.IsNorm) (hacc : acc.IsNorm)
    (hok : (if (e &&& 1 == 1) = true then mul acc base else pure acc).ok) :
    (if (e &&& 1 == 1) = true then mul acc base else pure acc).get.val =
        acc.val * base.val ^ (e.toNat % 2) ∧
      (if (e &&& 1 == 1) = true then mul acc base else pure acc).get.IsNorm := by
  revert hok
  split
  · next ho =>
    intro hok
    have ho' := (and1_iff e).mp ho
    obtain ⟨v, nm⟩ := val_mul acc base hacc hb hok
    exact ⟨by rw [v, ho', Nat.pow_one], nm⟩
  · next ho =>
    intro _
    have ho' : e.toNat % 2 = 0 := by
      have := mt (and1_iff e).mpr ho; omega
    rw [ho']; simp [hacc]

public theorem powAcc_ok (base acc : BigNat) (e : USize) (hb : base.IsNorm) (hacc : acc.IsNorm)
    (_he0 : e.toNat ≠ 0) (hfit : (acc.n + base.n * e.toNat + 1) * 8 ≤ maxBytes) :
    (if (e &&& 1 == 1) = true then mul acc base else pure acc).ok ∧
      (if (e &&& 1 == 1) = true then mul acc base else pure acc).get.n ≤
        acc.n + base.n * (e.toNat % 2) := by
  split
  · next ho =>
    have ho' := (and1_iff e).mp ho
    have hok := mul_ok acc base hacc hb (by
      have : base.n ≤ base.n * e.toNat := Nat.le_mul_of_pos_right _ (by omega)
      omega)
    obtain ⟨v, nm⟩ := val_mul acc base hacc hb hok
    refine ⟨hok, ?_⟩
    rw [ho', Nat.mul_one]; exact n_le_of_mul _ _ _ nm v
  · exact ⟨trivial, by simp⟩

public theorem powLoop_spec (base : BigNat) (e : USize) (acc : BigNat) (hb : base.IsNorm)
    (hacc : acc.IsNorm) (hok : (powLoop base e acc).ok) :
    (powLoop base e acc).get.val = acc.val * base.val ^ e.toNat ∧
      (powLoop base e acc).get.IsNorm := by
  fun_induction powLoop base e acc with
  | case1 base acc => simp [hacc]
  | case2 base e acc h ih =>
    simp only [Res.bind_get, Res.bind_ok] at hok ⊢
    obtain ⟨hok1, hok2⟩ := hok
    obtain ⟨v, nm⟩ := powAcc_spec base acc e hb hacc hok1
    generalize (if (e &&& 1 == 1) = true then mul acc base else pure acc).get = acc' at v nm hok2 ⊢
    revert hok2
    split
    · next h1 =>
      intro _
      have he1 : e.toNat = 1 := by simpa using congrArg USize.toNat (beq_iff_eq.mp h1)
      rw [he1] at v
      exact ⟨by rw [he1]; exact v, nm⟩
    · next h1 =>
      simp only [Res.bind_get, Res.bind_ok]
      intro ⟨hokb, hok3⟩
      have he1 : e.toNat ≠ 1 :=
        fun h' => h1 (beq_iff_eq.mpr (USize.toNat_inj.mp (by simpa using h')))
      obtain ⟨vb, nb⟩ := val_mul base base hb hb hokb
      obtain ⟨v', n'⟩ := ih _ _ nb nm hok3
      refine ⟨?_, n'⟩
      rw [v', v, vb, shr1_toNat, Nat.mul_assoc, ← Nat.pow_two, ← Nat.pow_mul, ← Nat.pow_add,
        Nat.mod_add_div]

public theorem powLoop_ok (base : BigNat) (e : USize) (acc : BigNat) (hb : base.IsNorm)
    (hacc : acc.IsNorm) (hfit : (acc.n + base.n * e.toNat + 1) * 8 ≤ maxBytes) :
    (powLoop base e acc).ok := by
  fun_induction powLoop base e acc with
  | case1 base acc => trivial
  | case2 base e acc h ih =>
    have he0 : e.toNat ≠ 0 := fun h' => h (USize.toNat_inj.mp (by simpa using h'))
    simp only [Res.bind_ok]
    obtain ⟨hok1, sa⟩ := powAcc_ok base acc e hb hacc he0 hfit
    obtain ⟨-, nm⟩ := powAcc_spec base acc e hb hacc hok1
    refine ⟨hok1, ?_⟩
    generalize (if (e &&& 1 == 1) = true then mul acc base else pure acc).get = acc' at sa nm ⊢
    split
    · trivial
    · next h1 =>
      simp only [Res.bind_ok]
      have he1 : e.toNat ≠ 1 :=
        fun h' => h1 (beq_iff_eq.mpr (USize.toNat_inj.mp (by simpa using h')))
      have hsplit : base.n * e.toNat = base.n * (e.toNat % 2) + 2 * (base.n * (e.toNat / 2)) := by
        conv => lhs; rw [← Nat.mod_add_div e.toNat 2]
        rw [Nat.mul_add, Nat.mul_left_comm]
      have hq : 1 ≤ e.toNat / 2 := by omega
      have hbb : base.n * 2 ≤ base.n * e.toNat := Nat.mul_le_mul_left _ (by omega)
      have hokb := mul_ok base base hb hb (by omega)
      obtain ⟨vb, nb⟩ := val_mul base base hb hb hokb
      have sb := n_le_of_mul _ _ _ nb vb
      have hmono : (mul base base).get.n * (e.toNat / 2) ≤ 2 * (base.n * (e.toNat / 2)) := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
      exact ⟨hokb, ih _ _ nb nm (by rw [shr1_toNat]; omega)⟩

/-- `pow` computes `a ^ e` unless it runs out of memory. -/
public theorem pow_spec (a : BigNat) (e : USize) (ha : a.IsNorm) (hok : (pow a e).ok) :
    (pow a e).get.val = a.val ^ e.toNat ∧ (pow a e).get.IsNorm := by
  obtain ⟨v1, n1⟩ := val_one
  obtain ⟨v, nm⟩ := powLoop_spec a e (ofUInt64 1) ha n1 hok
  exact ⟨by rw [pow, v, v1, Nat.one_mul], nm⟩

/-- `pow` does not run out of memory if the bound on the size of `a ^ e` fits into `maxBytes`. -/
public theorem pow_ok (a : BigNat) (e : USize) (ha : a.IsNorm)
    (hfit : (a.n * e.toNat + 2) * 8 ≤ maxBytes) : (pow a e).ok := by
  obtain ⟨v1, n1⟩ := val_one
  have s1 : (ofUInt64 1).n ≤ 1 := (ofUInt64 1).n_le_of_val_lt n1 1 (by rw [v1]; decide)
  exact powLoop_ok a e (ofUInt64 1) ha n1 (by omega)

/-! ## Greatest common divisor -/

/-- `gcd` computes `Nat.gcd` unless it runs out of memory. -/
public theorem gcd_spec (a b : BigNat) (ha : a.IsNorm) (hb : b.IsNorm) (hok : (gcd a b).ok) :
    (gcd a b).get.val = Nat.gcd a.val b.val ∧ (gcd a b).get.IsNorm := by
  unfold gcd at *
  simp only [Res.bind_get, Res.bind_ok, Res.pure_get, Res.pure_ok, and_true] at *
  revert hok
  refine Loop.forIn_res_induct
    (Q := fun s : BigNat × BigNat => s.1.val = Nat.gcd a.val b.val ∧ s.1.IsNorm) (fun s => s.2.val)
    (fun s => s.1.IsNorm ∧ s.2.IsNorm ∧ Nat.gcd s.1.val s.2.val = Nat.gcd a.val b.val) ?_ (a, b)
    ⟨ha, hb, rfl⟩
  rintro ⟨x, y⟩ ⟨hx, hy, hg⟩
  dsimp only at hx hy hg ⊢
  by_cases hc : (y.usize != 0) = true
  · simp only [hc, ↓reduceIte, Res.bind_get, Res.bind_ok, Res.pure_get, Res.pure_ok, and_true]
    intro hok
    have hyn : 0 < y.n := by
      have : y.usize.toNat ≠ 0 :=
        fun h' => by simp at hc; exact hc (USize.toNat_inj.mp (by simpa using h'))
      rw [y.usize_toNat] at this; omega
    have hypos : 0 < y.val := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (y.pow_le_val hy hyn)
    obtain ⟨-, vr, -, nr⟩ := divMod_spec x y hx hy hok
    have hrl : (divMod x y).get.2.val < y.val := by rw [vr]; exact Nat.mod_lt _ hypos
    refine ⟨⟨hy, nr, ?_⟩, hrl⟩
    rw [vr, Nat.gcd_comm y.val, ← Nat.gcd_rec, Nat.gcd_comm, hg]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, Res.pure_get]
    intro _
    have : y.n = 0 := by
      have := y.usize_toNat; rw [show y.usize = 0 by simpa using hc] at this; simpa using this.symm
    have hv : y.val = 0 := by rw [BigNat.val, this]; rfl
    exact ⟨by rw [← hg, hv, Nat.gcd_zero_right], hx⟩

/-- `gcd` does not run out of memory if twice the larger operand fits into `maxBytes`. -/
public theorem gcd_ok (a b : BigNat) (ha : a.IsNorm) (hb : b.IsNorm)
    (hfit : (2 * max a.n b.n + 8) * 8 ≤ maxBytes) : (gcd a b).ok := by
  unfold gcd
  simp only [Res.bind_ok, Res.pure_ok, and_true]
  refine Loop.forIn_res_ok (fun s : BigNat × BigNat => s.2.val)
    (fun s => s.1.IsNorm ∧ s.2.IsNorm ∧ (2 * max s.1.n s.2.n + 8) * 8 ≤ maxBytes) ?_ (a, b)
    ⟨ha, hb, hfit⟩
  rintro ⟨x, y⟩ ⟨hx, hy, hfit⟩
  dsimp only at hx hy hfit ⊢
  by_cases hc : (y.usize != 0) = true
  · simp only [hc, ↓reduceIte, Res.bind_get, Res.bind_ok, Res.pure_get, Res.pure_ok, and_true]
    have hyn : 0 < y.n := by
      have : y.usize.toNat ≠ 0 :=
        fun h' => by simp at hc; exact hc (USize.toNat_inj.mp (by simpa using h'))
      rw [y.usize_toNat] at this; omega
    have hypos : 0 < y.val := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (y.pow_le_val hy hyn)
    have hok := divMod_ok x y hx hy (by omega)
    obtain ⟨-, vr, -, nr⟩ := divMod_spec x y hx hy hok
    have hrl : (divMod x y).get.2.val < y.val := by rw [vr]; exact Nat.mod_lt _ hypos
    have sr : (divMod x y).get.2.n ≤ y.n := (divMod x y).get.2.n_le_of_val_lt nr _
      (Nat.lt_of_lt_of_le hrl (Nat.le_of_lt y.val_lt))
    exact ⟨hok, ⟨hy, nr, by omega⟩, hrl⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, Res.pure_ok, Res.pure_get, and_self]

/-! ## Modular powers -/


public theorem bit_iff (e : BigNat) (i : USize) :
    (((getOr0 e (i >>> 6) >>> (i &&& 63).toUInt64) &&& 1) == 1) = true ↔ e.val.testBit i.toNat := by
  have h1 : ((getOr0 e (i >>> 6) >>> (i &&& 63).toUInt64) &&& 1).toNat =
      e.digit (i.toNat / 64) / 2 ^ (i.toNat % 64) % 2 := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, getOr0_toNat, shiftRight5_toNat, and31_toNat,
      show (i.toNat % 64) % 64 = i.toNat % 64 by omega, Nat.shiftRight_eq_div_pow]
    rw [UInt64.toNat_one, Nat.and_one_is_mod]
  rw [BigNat.testBit_val, Nat.testBit_eq_decide_div_mod_eq]
  constructor
  · intro h
    have := congrArg UInt64.toNat (beq_iff_eq.mp h)
    rw [h1] at this; simpa using this
  · intro h
    apply beq_iff_eq.mpr; apply UInt64.toNat_inj.mp
    rw [h1]; simpa using h


public theorem mulModIf_spec (c : Prop) [Decidable c] (x y m : BigNat) (hx : x.IsNorm)
    (hy : y.IsNorm) (hm : m.IsNorm) (hxl : x.val < m.val)
    (hok : (if c then (do return (← divMod (← mul x y) m).2) else pure x : Res BigNat).ok) :
    (if c then (do return (← divMod (← mul x y) m).2) else pure x : Res BigNat).get.val =
        (if c then x.val * y.val % m.val else x.val) ∧
      (if c then (do return (← divMod (← mul x y) m).2) else pure x : Res BigNat).get.IsNorm ∧
      (if c then (do return (← divMod (← mul x y) m).2) else pure x : Res BigNat).get.val <
        m.val := by
  have hmpos : 0 < m.val := by omega
  revert hok
  split
  · simp only [Res.bind_get, Res.bind_ok, Res.pure_get]
    intro ⟨hok1, hok2, _⟩
    obtain ⟨vp, np⟩ := val_mul x y hx hy hok1
    obtain ⟨-, vr, -, nr⟩ := divMod_spec (mul x y).get m np hm hok2
    exact ⟨by rw [vr, vp], nr, by rw [vr]; exact Nat.mod_lt _ hmpos⟩
  · intro _
    exact ⟨rfl, hx, hxl⟩

public theorem mulModIf_ok (c : Prop) [Decidable c] (x y m : BigNat) (hx : x.IsNorm)
    (hy : y.IsNorm) (hm : m.IsNorm) (hxl : x.val < m.val) (hyl : y.val < m.val)
    (hfit : (4 * m.n + 8) * 8 ≤ maxBytes) :
    (if c then (do return (← divMod (← mul x y) m).2) else pure x : Res BigNat).ok := by
  split
  · simp only [Res.bind_ok, Res.pure_ok, and_true]
    have sx := x.n_le_of_val_lt hx _ (Nat.lt_of_lt_of_le hxl (Nat.le_of_lt m.val_lt))
    have sy := y.n_le_of_val_lt hy _ (Nat.lt_of_lt_of_le hyl (Nat.le_of_lt m.val_lt))
    have hok1 := mul_ok x y hx hy (by omega)
    obtain ⟨vp, np⟩ := val_mul x y hx hy hok1
    have sp := n_le_of_mul _ _ _ np vp
    exact ⟨hok1, divMod_ok _ m np hm (by omega)⟩
  · trivial

public theorem powModLoop_ok (e m : BigNat) (hm : m.IsNorm)
    (hfit : (4 * m.n + 8) * 8 ≤ maxBytes) (nbits i : USize) (base acc : BigNat) (hb : base.IsNorm)
    (hacc : acc.IsNorm) (hbl : base.val < m.val) (hal : acc.val < m.val) :
    (powModLoop e m nbits i base acc).ok := by
  fun_induction powModLoop e m nbits i base acc with
  | case1 i base acc h bit ih =>
    simp only [Res.bind_ok]
    have hokA := mulModIf_ok ((bit == 1) = true) acc base m hacc hb hm hal hbl hfit
    have hokB := mulModIf_ok (i + 1 < nbits) base base m hb hb hm hbl hbl hfit
    obtain ⟨-, na', la'⟩ := mulModIf_spec _ acc base m hacc hb hm hal hokA
    obtain ⟨-, nb', lb'⟩ := mulModIf_spec _ base base m hb hb hm hbl hokB
    exact ⟨hokA, hokB, ih _ _ nb' na' lb' la'⟩
  | case2 => trivial

/--
`powMod` does not run out of memory if twice `a` and four times `m` fit into `maxBytes`, for
`m > 1`.
-/
public theorem powMod_ok (a e m : BigNat) (ha : a.IsNorm) (hm : m.IsNorm) (hm1 : 1 < m.val)
    (hfit : (max (2 * a.n) (4 * m.n) + 8) * 8 ≤ maxBytes) : (powMod a e m).ok := by
  obtain ⟨v1, n1⟩ := val_one
  have hmpos : 0 < m.val := by omega
  unfold powMod
  split
  · trivial
  · simp only [Res.bind_ok]
    have hok1 := divMod_ok a m ha hm (by omega)
    obtain ⟨-, vr, -, nr⟩ := divMod_spec a m ha hm hok1
    have hrl : (divMod a m).get.2.val < m.val := by rw [vr]; exact Nat.mod_lt _ hmpos
    exact ⟨hok1, powModLoop_ok e m hm (by omega) _ _ _ _ nr n1 hrl (by rw [v1]; exact hm1)⟩

public theorem powModLoop_spec (e m : BigNat) (hm : m.IsNorm) (hm1 : 1 < m.val) (A : Nat)
    (nbits : USize) (hnb : e.val < 2 ^ nbits.toNat)
    (i : USize) (base acc : BigNat) (hb : base.IsNorm) (hacc : acc.IsNorm) (hi : i.toNat ≤ nbits.toNat)
    (hbase : i.toNat < nbits.toNat → base.val = A ^ (2 ^ i.toNat) % m.val)
    (hbl : base.val < m.val) (hav : acc.val = A ^ (e.val % 2 ^ i.toNat) % m.val)
    (hok : (powModLoop e m nbits i base acc).ok) :
    (powModLoop e m nbits i base acc).get.val = A ^ e.val % m.val ∧
      (powModLoop e m nbits i base acc).get.IsNorm := by
  have hmpos : 0 < m.val := by omega
  fun_induction powModLoop e m nbits i base acc with
  | case1 i base acc h bit ih =>
    simp only [Res.bind_get, Res.bind_ok] at hok ⊢
    obtain ⟨hokA, hokB, hokL⟩ := hok
    have hlt := USize.lt_iff_toNat_lt.mp h
    have hsucc : (i + 1).toNat = i.toNat + 1 := toNat_succ_of_lt_size (by
      have := nbits.toNat_lt_size; omega)
    have hbv := hbase hlt
    have hal : acc.val < m.val := by rw [hav]; exact Nat.mod_lt _ hmpos
    have hsplit : e.val % 2 ^ (i.toNat + 1) =
        e.val % 2 ^ i.toNat + 2 ^ i.toNat * (e.val / 2 ^ i.toNat % 2) := by
      rw [Nat.pow_succ, Nat.mod_mul]
    obtain ⟨va', na', la'⟩ := mulModIf_spec _ acc base m hacc hb hm hal hokA
    obtain ⟨vb', nb', lb'⟩ := mulModIf_spec _ base base m hb hb hm hbl hokB
    refine ih _ _ nb' na' (by rw [hsucc]; omega) ?_ lb' ?_ hokL
    · intro h'
      rw [vb', hsucc]
      rw [hsucc] at h'
      rw [ite_eq_left (USize.lt_iff_toNat_lt.mpr (by rw [hsucc]; exact h')), hbv, ← Nat.mul_mod,
        ← Nat.pow_add, Nat.pow_succ 2, Nat.mul_two]
    · rw [va', hsucc]
      split
      · next hbit =>
        have ht := (bit_iff e i).mp hbit
        rw [Nat.testBit_eq_decide_div_mod_eq] at ht
        have ht' : e.val / 2 ^ i.toNat % 2 = 1 := by simpa using ht
        rw [hav, hbv, ← Nat.mul_mod, ← Nat.pow_add, hsplit, ht', Nat.mul_one]
      · next hbit =>
        have ht : e.val / 2 ^ i.toNat % 2 = 0 := by
          have h1 := mt (bit_iff e i).mpr hbit
          rw [Nat.testBit_eq_decide_div_mod_eq] at h1
          have : ¬ e.val / 2 ^ i.toNat % 2 = 1 := by simpa using h1
          omega
        rw [hav, hsplit, ht, Nat.mul_zero, Nat.add_zero]
  | case2 i base acc h =>
    have hge := not_lt_toNat h
    rw [Res.pure_get, hav, show i.toNat = nbits.toNat by omega, Nat.mod_eq_of_lt hnb]
    exact ⟨rfl, hacc⟩

/-- `powMod` computes `a ^ e % m` for `m > 1` unless it runs out of memory. -/
public theorem powMod_spec (a e m : BigNat) (ha : a.IsNorm) (he : e.IsNorm) (hm : m.IsNorm)
    (hm1 : 1 < m.val) (hok : (powMod a e m).ok) :
    (powMod a e m).get.val = a.val ^ e.val % m.val ∧ (powMod a e m).get.IsNorm := by
  obtain ⟨v1, n1⟩ := val_one
  have hmpos : 0 < m.val := by omega
  revert hok
  unfold powMod
  split
  · next h =>
    intro _
    have : e.n = 0 := by
      have := e.usize_toNat; rw [beq_iff_eq.mp h] at this; simpa using this.symm
    have hv : e.val = 0 := by rw [BigNat.val, this]; rfl
    exact ⟨by rw [Res.pure_get, v1, hv, Nat.pow_zero, Nat.mod_eq_of_lt hm1], n1⟩
  · next h =>
    simp only [Res.bind_get, Res.bind_ok]
    intro ⟨hok1, hok2⟩
    have hen : 0 < e.n := by
      have : e.usize.toNat ≠ 0 :=
        fun h' => h (beq_iff_eq.mpr (USize.toNat_inj.mp (by simpa using h')))
      rw [e.usize_toNat] at this; omega
    have hev : e.val ≠ 0 := by
      have := e.pow_le_val he hen; have := Nat.two_pow_pos (64 * (e.n - 1)); omega
    have hl := log2_spec e he
    have hlb : Nat.log2 e.val < 64 * e.n := (Nat.log2_lt hev).mpr e.val_lt
    have hnb : (log2 e + 1).toNat = Nat.log2 e.val + 1 := by
      rw [toNat_succ_of_lt_size (by have := e.n_mul_32_lt; omega), hl]
    obtain ⟨-, vr, -, nr⟩ := divMod_spec a m ha hm hok1
    have hrl : (divMod a m).get.2.val < m.val := by rw [vr]; exact Nat.mod_lt _ hmpos
    refine powModLoop_spec e m hm hm1 a.val _ (by rw [hnb]; exact Nat.lt_log2_self) 0 _ _
      nr n1 (by simp) (fun _ => by rw [vr]; simp) hrl ?_ hok2
    rw [v1, USize.toNat_zero, Nat.pow_zero, Nat.mod_one, Nat.pow_zero, Nat.mod_eq_of_lt hm1]

end Nat.Big
