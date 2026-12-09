module

import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Extra
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
public import Verif.Init.Data.Nat.Big.Algo

/-! Correctness of decimal conversion. -/

namespace Nat.Big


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
      rw [Nat.pow_succ]; omega
    · rw [Nat.pow_succ]; omega

/-- All bytes of `b[lo, lo + len)` are decimal digits. -/
@[expose] public def AllDigits (b : ByteArray) (lo len : Nat) : Prop :=
  ∀ k, k < len → ('0'.toUInt8 ≤ b[lo + k]! && b[lo + k]! ≤ '9'.toUInt8) = true

/-- Splitting a range of digits into a high part and the `L` low digits. -/
public theorem decRange_add (b : ByteArray) (lo m L : Nat) (h : AllDigits b (lo + m) L) :
    decRange b lo (m + L) = decRange b lo m * 10 ^ L + decRange b (lo + m) L := by
  induction L with
  | zero => simp [decRange]
  | succ L ih =>
    have hd := h L (by omega)
    rw [← Nat.add_assoc, decRange, decRange, ← Nat.add_assoc lo m L, ite_eq_left hd, ite_eq_left hd,
      ih (fun k hk => h k (by omega)), Nat.pow_succ]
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
      rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by simp; omega))]; simp
    have hpow : 10 ^ n.toNat = 10 * 10 ^ (n.toNat - 1) := by
      have e : n.toNat = (n.toNat - 1) + 1 := by omega
      conv => lhs; rw [e]
      rw [Nat.pow_succ, Nat.mul_comm]
    have hacc : (acc * 10).toNat = acc.toNat * 10 := by
      rw [UInt32.toNat_mul]
      have : acc.toNat * 10 ≤ acc.toNat * 10 ^ n.toNat := by
        rw [hpow]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
      exact Nat.mod_eq_of_lt (by simp; omega)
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
      Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by omega) (by omega))
    have hch : (st.chunk * 10 + (b[lo + k]! - '0'.toUInt8).toUInt32).toNat =
        st.chunk.toNat * 10 + (b[lo + k]!.toNat - 48) := by
      have e : (b[lo + k]! - '0'.toUInt8).toNat = b[lo + k]!.toNat - 48 := by
        rw [UInt8.toNat_sub_of_le _ _ hd'.1]; rfl
      rw [UInt32.toNat_add, UInt32.toNat_mul, UInt8.toNat_toUInt32, e]
      simp only [show (10 : UInt32).toNat = 10 from rfl]
      have : (10 : Nat) ^ 8 = 100000000 := rfl
      rw [Nat.mod_eq_of_lt (show st.chunk.toNat * 10 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (by omega)]
    split
    · next h9 =>
      simp only [Res.bind_get, Res.bind_ok, Res.pure_get]
      intro ⟨hok, _⟩
      have h9' : st.ndig.toNat = 8 := by
        have := congrArg UInt32.toNat (beq_iff_eq.mp h9)
        rw [UInt32.toNat_add] at this; simp at this; omega
      obtain ⟨v, nm⟩ := val_mulAddSmall st.acc 1000000000
        (st.chunk * 10 + (b[lo + k]! - '0'.toUInt8).toUInt32).toUInt64 hok
      refine ⟨?_, by simp, by simp, nm⟩
      simp only [UInt32.toNat_zero, Nat.pow_zero, Nat.mul_one, Nat.add_zero]
      rw [v, UInt32.toNat_toUInt64, hch, ← hv, h9']
      simp only [show (1000000000 : UInt64).toNat = 1000000000 from rfl]
      omega
    · next h9 =>
      intro _
      simp only [Res.pure_get]
      have h9' : st.ndig.toNat + 1 ≠ 9 := fun h' => h9 (beq_iff_eq.mpr (UInt32.toNat_inj.mp (by
        rw [UInt32.toNat_add]; simp; omega)))
      have hn1 : (st.ndig + 1).toNat = st.ndig.toNat + 1 := by rw [UInt32.toNat_add]; simp; omega
      refine ⟨?_, by simp only [hn1]; omega, ?_, ha⟩
      · simp only [hn1, hch, Nat.pow_succ]
        rw [← hv]; grind
      · simp only [hn1, hch, Nat.pow_succ]; omega
  · intro _
    exact ⟨hv, hn, hc, ha⟩

public theorem ofDecimalStep_ok (st : DecimalState) (b : ByteArray) (lo k : Nat)
    (hst : st.Inv (decRange b lo k)) (hfit : (k + 2) * 8 ≤ maxBytes) :
    (ofDecimalStep st b[lo + k]!).ok := by
  obtain ⟨hv, hn, hc, ha⟩ := hst
  have hacc : st.acc.val ≤ decRange b lo k := by
    rw [← hv]; exact Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
      (Nat.le_add_right _ _)
  unfold ofDecimalStep
  split
  · split
    · simp only [Res.bind_ok, Res.pure_ok, and_true]
      have hsz : st.acc.n ≤ k := st.acc.n_le_of_val_lt ha k (Nat.lt_of_le_of_lt hacc
        (Nat.lt_of_lt_of_le (decRange_lt b lo k) (by
          rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide) k)))
      exact mulAddSmall_ok _ _ _ (by omega)
    · trivial
  · trivial

public theorem ofDecimalLoop_spec (b : ByteArray) (stop lo : Nat) (hstop : stop ≤ b.size)
    (i : Nat) (st : DecimalState) (hlo : lo ≤ i) (hi : i ≤ stop)
    (hst : st.Inv (decRange b lo (i - lo))) (hok : (ofDecimalLoop b stop i st).ok) :
    (ofDecimalLoop b stop i st).get.Inv (decRange b lo (stop - lo)) := by
  fun_induction ofDecimalLoop b stop i st with
  | case1 i st h ih =>
    simp only [Res.bind_get, Res.bind_ok] at hok ⊢
    have hi' : lo + (i - lo) = i := by omega
    have hs := ofDecimalStep_spec st b lo (i - lo) hst
      (by rw [hi', getElem!_pos b i h.2]; exact hok.1)
    rw [hi', getElem!_pos b i h.2, show i - lo + 1 = i + 1 - lo by omega] at hs
    exact ih _ (by omega) (by omega) hs hok.2
  | case2 i st h => rw [show i = stop by have := hstop; omega] at hst; exact hst

public theorem ofDecimalLoop_ok (b : ByteArray) (stop lo : Nat)
    (hfit : (stop - lo + 2) * 8 ≤ maxBytes) (i : Nat) (st : DecimalState) (hlo : lo ≤ i)
    (hi : i ≤ stop) (hst : st.Inv (decRange b lo (i - lo))) :
    (ofDecimalLoop b stop i st).ok := by
  fun_induction ofDecimalLoop b stop i st with
  | case1 i st h ih =>
    simp only [Res.bind_ok]
    have hi' : lo + (i - lo) = i := by omega
    have hok := ofDecimalStep_ok st b lo (i - lo) hst (by omega)
    have hs := ofDecimalStep_spec st b lo (i - lo) hst hok
    rw [hi', getElem!_pos b i h.2] at hok hs
    rw [show i - lo + 1 = i + 1 - lo by omega] at hs
    exact ⟨hok, ih _ (by omega) (by omega) hs⟩
  | case2 i st h => trivial

/-- `ofDigits` computes the value of the decimal digits among the bytes `b[lo, lo + len)`. -/
public theorem ofDigits_spec (b : ByteArray) (lo len : Nat) (hlen : lo + len ≤ b.size)
    (hok : (ofDigits b lo len).ok) :
    (ofDigits b lo len).get.val = decRange b lo len ∧ (ofDigits b lo len).get.IsNorm := by
  unfold ofDigits at *
  simp only [Res.bind_get, Res.bind_ok] at *
  obtain ⟨hok1, hok2⟩ := hok
  obtain ⟨hv, hn, hc, ha⟩ := ofDecimalLoop_spec b (lo + len) lo hlen lo ⟨BigNat.empty, 0, 0⟩
    (Nat.le_refl _) (by omega) ⟨by simp [decRange], by simp, by simp, BigNat.isNorm_empty⟩ hok1
  rw [show lo + len - lo = len by omega] at hv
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
  have hok1 := ofDecimalLoop_ok b (lo + len) lo (by omega) lo ⟨BigNat.empty, 0, 0⟩
    (Nat.le_refl _) (by omega) hinv
  obtain ⟨hv, -, -, ha⟩ := ofDecimalLoop_spec b (lo + len) lo hlen lo ⟨BigNat.empty, 0, 0⟩
    (Nat.le_refl _) (by omega) hinv hok1
  refine ⟨hok1, ?_⟩
  rw [show lo + len - lo = len by omega] at hv
  generalize (ofDecimalLoop b (lo + len) lo ⟨BigNat.empty, 0, 0⟩).get = st at hv ha ⊢
  have hacc : st.acc.val ≤ decRange b lo len := by
    rw [← hv]; exact Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
      (Nat.le_add_right _ _)
  have hsz : st.acc.n ≤ len := st.acc.n_le_of_val_lt ha _ (Nat.lt_of_le_of_lt hacc
    (Nat.lt_of_lt_of_le (decRange_lt _ _ _) (by
      rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide) _)))
  exact mulAddSmall_ok _ _ _ (by omega)


/-! ## Correctness of printing -/

public theorem toNat_natToUInt32 (n : Nat) (h : n < 2 ^ 32) : n.toUInt32.toNat = n := by
  show (UInt32.ofNat n).toNat = n
  rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt h

public theorem back!_eq_getLast {α} [Inhabited α] (arr : Array α) (h : arr.toList ≠ []) :
    arr.back! = arr.toList.getLast h := by
  rcases arr with ⟨l⟩
  have hl : 0 < l.length := List.length_pos_iff.mpr h
  simp only [Array.back!, List.getLast_eq_getElem] at *
  rw [getElem!_pos ({ toList := l } : Array α) _ (by simp; omega)]
  simp

/-- The base-`10^9` digits of `n`, least significant first. -/
@[expose] public def chunkList (n : Nat) : List UInt32 :=
  if h : n = 0 then [] else (n % 1000000000).toUInt32 :: chunkList (n / 1000000000)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

/-- Two steps of `chunkList`, splitting off `n % 10^18` at once. -/
public theorem chunkList_two (n : Nat) (hn : n ≠ 0) :
    chunkList n = (n % 1000000000000000000 % 1000000000).toUInt32 ::
      if n / 1000000000000000000 = 0 ∧ n % 1000000000000000000 < 1000000000 then []
      else (n % 1000000000000000000 / 1000000000).toUInt32 :: chunkList (n / 1000000000000000000) := by
  rw [chunkList.eq_def n, dite_eq_right hn,
    show n % 1000000000 = n % 1000000000000000000 % 1000000000 by omega]
  congr 1
  split
  · next h =>
    rw [show n / 1000000000 = 0 by omega, chunkList]; simp
  · next h =>
    rw [chunkList.eq_def (n / 1000000000), dite_eq_right (by omega),
      show n / 1000000000 % 1000000000 = n % 1000000000000000000 / 1000000000 by omega,
      show n / 1000000000 / 1000000000 = n / 1000000000000000000 by omega]

public theorem chunksLoop_spec (a : BigNat) (acc : Array UInt32) (ha : a.IsNorm) :
    (chunksLoop a acc).toList = acc.toList ++ chunkList a.val := by
  unfold chunksLoop
  simp only [Id.run_bind, Id.run_pure]
  refine Loop.forIn_id_induct (Q := fun s : BigNat × Array UInt32 =>
      s.2.toList = acc.toList ++ chunkList a.val) (fun s => s.1.val)
    (fun s => s.1.IsNorm ∧ s.2.toList ++ chunkList s.1.val = acc.toList ++ chunkList a.val)
    ?_ (a, acc) ?_
  rotate_left
  · exact ⟨ha, rfl⟩
  rintro ⟨x, xs⟩ ⟨hx, hinv⟩
  dsimp only at hx hinv ⊢
  by_cases h : (x.usize != 0) = true
  · simp only [h, ↓reduceIte]
    have hn : 0 < x.n := by
      have : x.usize.toNat ≠ 0 :=
        fun h' => by simp at h; exact h (USize.toNat_inj.mp (by simpa using h'))
      rw [x.usize_toNat] at this; omega
    have hpos : x.val ≠ 0 := by
      have := x.pow_le_val hx hn; have := Nat.two_pow_pos (64 * (x.n - 1)); omega
    obtain ⟨hq, hr, hqn⟩ := val_divModSmall x 1000000000000000000 (by decide)
    simp only [show (1000000000000000000 : UInt64).toNat = 1000000000000000000 from rfl] at hq hr
    rw [chunkList_two _ hpos, ← hq, ← hr] at hinv
    have hqlt : (divModSmall x 1000000000000000000).1.val < x.val := by
      rw [hq]; exact Nat.div_lt_self (by omega) (by decide)
    generalize divModSmall x 1000000000000000000 = p at hq hr hqn hinv hqlt ⊢
    obtain ⟨q, r⟩ := p
    dsimp only at hq hr hqn hinv hqlt ⊢
    have hrl : r.toNat < 1000000000000000000 := by rw [hr]; omega
    have hlo : (r % 1000000000).toUInt32 = (r.toNat % 1000000000).toUInt32 := by
      apply UInt32.toNat_inj.mp
      have hm : r.toNat % 1000000000 < 2 ^ 32 := by omega
      rw [UInt64.toNat_toUInt32, UInt64.toNat_mod,
        show (1000000000 : UInt64).toNat = 1000000000 from rfl, Nat.mod_eq_of_lt hm,
        toNat_natToUInt32 _ hm]
    have hhi : (r / 1000000000).toUInt32 = (r.toNat / 1000000000).toUInt32 := by
      apply UInt32.toNat_inj.mp
      have hm : r.toNat / 1000000000 < 2 ^ 32 := by omega
      rw [UInt64.toNat_toUInt32, UInt64.toNat_div,
        show (1000000000 : UInt64).toNat = 1000000000 from rfl, Nat.mod_eq_of_lt hm,
        toNat_natToUInt32 _ hm]
    have hz : q.usize = 0 ↔ q.val = 0 := by
      constructor
      · intro h0
        have : q.n = 0 := by have := q.usize_toNat; rw [h0] at this; simpa using this.symm
        rw [BigNat.val, this]; rfl
      · intro hv
        have := q.n_le_of_val_lt hqn 0 (by rw [hv]; decide)
        exact USize.toNat_inj.mp (by rw [q.usize_toNat]; simp; omega)
    have hc : ((q.usize != 0 || decide (r ≥ 1000000000)) = true) ↔
        ¬(q.val = 0 ∧ r.toNat < 1000000000) := by
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, hz, decide_eq_true_eq, ge_iff_le,
        UInt64.le_iff_toNat_le, show (1000000000 : UInt64).toNat = 1000000000 from rfl]
      omega
    by_cases hb : q.val = 0 ∧ r.toNat < 1000000000
    · rw [ite_eq_right (fun h' => hc.mp h' hb)]
      rw [ite_eq_left hb] at hinv
      refine ⟨⟨hqn, ?_⟩, hqlt⟩
      rw [← hinv, Array.toList_push, hlo, hb.1]
      simp [chunkList]
    · rw [ite_eq_left (hc.mpr hb)]
      rw [ite_eq_right hb] at hinv
      refine ⟨⟨hqn, ?_⟩, hqlt⟩
      rw [← hinv, Array.toList_push, Array.toList_push, hlo, hhi]
      simp
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    have : x.n = 0 := by
      have := x.usize_toNat; rw [show x.usize = 0 by simpa using h] at this
      simpa using this.symm
    have hv : x.val = 0 := by rw [BigNat.val, this]; rfl
    rw [← hinv, hv]
    simp [chunkList]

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
      omega
    rw [Nat.toDigits_eq_ite (by decide), ite_eq_right (by omega), padDigits]
    have hd : (q * 10 ^ (k + 1) + r) / 10 = q * 10 ^ k + r / 10 := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ (by decide),
        Nat.add_comm]
    have hm : (q * 10 ^ (k + 1) + r) % 10 = r % 10 := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.add_comm, Nat.add_mul_mod_self_right]
    rw [hd, hm, ih (r / 10) (by rw [Nat.pow_succ] at hr; omega), List.append_assoc]

public theorem padDigits_zero (k : Nat) : padDigits k 0 = List.replicate k '0' := by
  induction k with
  | zero => rfl
  | succ k ih => rw [padDigits, Nat.zero_div, ih, Nat.zero_mod, List.replicate_succ']; simp

public theorem padDigits_eq (k : Nat) (hk : 0 < k) (r : Nat) (hr : r < 10 ^ k) :
    padDigits k r = List.replicate (k - (Nat.toDigits 10 r).length) '0' ++ Nat.toDigits 10 r := by
  induction k generalizing r with
  | zero => omega
  | succ k ih =>
    rw [padDigits]
    by_cases h10 : 10 ≤ r
    · have hk' : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · subst h; simp at hr; omega
        · exact h
      rw [ih hk' (r / 10) (by rw [Nat.pow_succ] at hr; omega),
        Nat.toDigits_eq_ite (n := r) (by decide), ite_eq_right (by omega), List.length_append,
        List.length_singleton, List.append_assoc]
      congr 2
      omega
    · rw [show r / 10 = 0 by omega, padDigits_zero, Nat.toDigits_of_lt_base (by omega),
        show r % 10 = r by omega]
      simp

public theorem toList_toString_uint32 (c : UInt32) : (toString c).toList = Nat.toDigits 10 c.toNat := by
  show (toString c.toNat).toList = _
  rw [Nat.toString_eq_repr, Nat.toList_repr]

public theorem toList_pushn (s : String) (c : Char) (n : Nat) :
    (s.pushn c n).toList = s.toList ++ List.replicate n c := by
  rw [String.pushn_eq_iterate_push]
  induction n with
  | zero => simp [Nat.iterate]
  | succ n ih =>
    rw [Nat.iterate, String.toList_push, ih, List.replicate_succ', List.append_assoc]

/-- The digits of the chunks, most significant chunk first, padding all but the top one. -/
@[expose] public def renderChunks : List UInt32 → List Char
  | [] => []
  | [c] => Nat.toDigits 10 c.toNat
  | c :: rest => renderChunks rest ++ padDigits 9 c.toNat

public theorem renderChunks_chunkList (n : Nat) (hn : 0 < n) :
    renderChunks (chunkList n) = Nat.toDigits 10 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [chunkList.eq_def, dite_eq_right (by omega)]
    have hr : ((n % 1000000000).toUInt32).toNat = n % 1000000000 := by
      exact toNat_natToUInt32 _ (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))
    by_cases hq : n / 1000000000 = 0
    · rw [hq, chunkList.eq_def, dite_eq_left rfl, renderChunks, hr, Nat.mod_eq_of_lt (by omega)]
    · have hq' : 0 < n / 1000000000 := Nat.pos_of_ne_zero hq
      have hne : chunkList (n / 1000000000) ≠ [] := by
        rw [chunkList.eq_def, dite_eq_right hq]; simp
      obtain ⟨c, rest, hcr⟩ : ∃ c rest, chunkList (n / 1000000000) = c :: rest :=
        match h : chunkList (n / 1000000000), hne with
        | c :: rest, _ => ⟨c, rest, rfl⟩
      rw [hcr, renderChunks.eq_3 _ _ (by simp), ← hcr, ih _ (Nat.div_lt_self (by omega) (by decide)) hq', hr]
      conv => rhs; rw [← Nat.div_add_mod n 1000000000]
      rw [Nat.mul_comm, show (1000000000 : Nat) = 10 ^ 9 from rfl,
        toDigits_mul_add _ hq' 9 _ (Nat.mod_lt _ (by decide))]

public theorem foldr_render (L : List UInt32) (hL : L ≠ []) :
    List.foldr (fun c s => s ++ padDigits 9 c.toNat) (Nat.toDigits 10 (L.getLast hL).toNat)
      L.dropLast = renderChunks L := by
  induction L with
  | nil => contradiction
  | cons c rest ih =>
    rcases rest with _ | ⟨d, rest⟩
    · simp [renderChunks]
    · rw [List.dropLast_cons_cons, List.foldr_cons, List.getLast_cons (by simp),
        ih (by simp)]
      exact (renderChunks.eq_3 c (d :: rest) (by simp)).symm

public theorem padDigits_chunk (c : UInt32) (hc : c.toNat < 10 ^ 9) :
    ("".pushn '0' (9 - (toString c).length) ++ toString c).toList = padDigits 9 c.toNat := by
  rw [String.toList_append, toList_pushn, ← String.length_toList, toList_toString_uint32,
    padDigits_eq 9 (by decide) _ hc]
  simp

public theorem chunkList_lt (n : Nat) : ∀ c ∈ chunkList n, c.toNat < 10 ^ 9 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro c hc
    rw [chunkList.eq_def] at hc
    split at hc
    · simp at hc
    · rcases List.mem_cons.mp hc with h | h
      · subst h
        rw [toNat_natToUInt32 _ (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))]
        exact Nat.mod_lt _ (by decide)
      · exact ih _ (Nat.div_lt_self (by omega) (by decide)) c h

public theorem foldr_string (L : List UInt32) (hL : ∀ c ∈ L, c.toNat < 10 ^ 9) (top : UInt32) :
    (List.foldr (fun c s => s ++ "".pushn '0' (9 - (toString c).length) ++ toString c)
      (toString top) L).toList =
    List.foldr (fun c s => s ++ padDigits 9 c.toNat) (Nat.toDigits 10 top.toNat) L := by
  induction L with
  | nil => exact toList_toString_uint32 top
  | cons c rest ih =>
    rw [List.foldr_cons, List.foldr_cons, String.append_assoc, String.toList_append,
      padDigits_chunk c (hL c (by simp)), ih (fun d hd => hL d (by simp [hd]))]

/-- `renderDecimal` renders the chunks of `v` as the decimal representation of `v`. -/
public theorem renderDecimal_spec (arr : Array UInt32) (v : Nat) (hc : arr.toList = chunkList v) :
    (renderDecimal arr).toList = Nat.toDigits 10 v := by
  unfold renderDecimal
  split
  · next h =>
    have : chunkList v = [] := by rw [← hc]; simpa using h
    have h0 : v = 0 := by
      rw [chunkList.eq_def] at this; split at this
      · assumption
      · simp at this
    rw [h0, Nat.toDigits_zero]; rfl
  · next h =>
    have hne : arr.toList ≠ [] := by simpa using h
    have hpos : 0 < v := by
      rcases Nat.eq_zero_or_pos v with h0 | h0
      · rw [h0, chunkList.eq_def, dite_eq_left rfl] at hc; exact absurd hc hne
      · exact h0
    dsimp only
    rw [← Array.foldr_toList, Array.toList_pop, back!_eq_getLast arr hne]
    rw [← renderChunks_chunkList _ hpos, ← hc, ← foldr_render _ hne]
    exact foldr_string _ (fun c h => chunkList_lt v c (hc ▸ List.dropLast_subset _ h)) _

/-- The base-`10^9` digits of `n`, least significant first, padded with zeros to `len` digits. -/
@[expose] public def chunkListPad (n len : Nat) : List UInt32 :=
  chunkList n ++ List.replicate (len - (chunkList n).length) 0

public theorem chunkListPad_zero (n : Nat) : chunkListPad n 0 = chunkList n := by
  simp [chunkListPad]

public theorem chunkList_pos (n : Nat) (hn : n ≠ 0) :
    chunkList n = (n % 1000000000).toUInt32 :: chunkList (n / 1000000000) := by
  rw [chunkList.eq_def, dite_eq_right hn]

public theorem chunkListPad_succ (n m : Nat) :
    chunkListPad n (m + 1) = (n % 1000000000).toUInt32 :: chunkListPad (n / 1000000000) m := by
  by_cases hn : n = 0
  · subst hn
    simp [chunkListPad, chunkList.eq_def, List.replicate_succ]
  · simp only [chunkListPad, chunkList_pos n hn, List.length_cons, List.cons_append]
    rw [Nat.add_sub_add_right]

public theorem length_chunkList_le (m r : Nat) (hr : r < 10 ^ (9 * m)) :
    (chunkList r).length ≤ m := by
  induction m generalizing r with
  | zero => simp at hr; subst hr; simp [chunkList.eq_def]
  | succ m ih =>
    by_cases hn : r = 0
    · subst hn; simp [chunkList.eq_def]
    · rw [chunkList_pos r hn, List.length_cons]
      have := ih (r / 1000000000) (by
        rw [Nat.div_lt_iff_lt_mul (by decide)]
        rw [show 9 * (m + 1) = 9 * m + 9 by omega, Nat.pow_add] at hr
        exact hr)
      omega

public theorem length_chunkListPad (m r : Nat) (hr : r < 10 ^ (9 * m)) :
    (chunkListPad r m).length = m := by
  have := length_chunkList_le m r hr
  simp only [chunkListPad, List.length_append, List.length_replicate]
  omega

public theorem chunkList_split (q : Nat) (hq : 0 < q) (m r : Nat) (hr : r < 10 ^ (9 * m)) :
    chunkList (q * 10 ^ (9 * m) + r) = chunkListPad r m ++ chunkList q := by
  induction m generalizing r with
  | zero => simp at hr; subst hr; simp [chunkListPad, chunkList.eq_def (n := 0)]
  | succ m ih =>
    have he : 10 ^ (9 * (m + 1)) = 10 ^ (9 * m) * 1000000000 := by
      rw [show 9 * (m + 1) = 9 * m + 9 by omega, Nat.pow_add]
    have hp : 0 < 10 ^ (9 * m) := Nat.pow_pos (by decide)
    have hpos : q * 10 ^ (9 * (m + 1)) + r ≠ 0 := by
      have : 0 < q * 10 ^ (9 * (m + 1)) := Nat.mul_pos hq (Nat.pow_pos (by decide))
      omega
    have hmod : (q * 10 ^ (9 * (m + 1)) + r) % 1000000000 = r % 1000000000 := by
      rw [he, ← Nat.mul_assoc, Nat.add_comm, Nat.add_mul_mod_self_right]
    have hdiv : (q * 10 ^ (9 * (m + 1)) + r) / 1000000000 = q * 10 ^ (9 * m) + r / 1000000000 := by
      rw [he, ← Nat.mul_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.add_comm]
    rw [chunkList_pos _ hpos, hmod, hdiv, chunkListPad_succ,
      ih (r / 1000000000) (by rw [Nat.div_lt_iff_lt_mul (by decide), ← he]; exact hr)]
    rfl

public theorem chunkListPad_split (q : Nat) (hq : 0 < q) (m r len : Nat) (hr : r < 10 ^ (9 * m)) :
    chunkListPad (q * 10 ^ (9 * m) + r) len = chunkListPad r m ++ chunkListPad q (len - m) := by
  have e : chunkListPad (q * 10 ^ (9 * m) + r) len = chunkList (q * 10 ^ (9 * m) + r) ++
      List.replicate (len - (chunkList (q * 10 ^ (9 * m) + r)).length) 0 := rfl
  have e2 : chunkListPad q (len - m) =
      chunkList q ++ List.replicate (len - m - (chunkList q).length) 0 := rfl
  rw [e, e2, chunkList_split q hq m r hr, List.length_append, length_chunkListPad m r hr,
    List.append_assoc, Nat.sub_sub]

public theorem usize_eq_zero_iff (a : BigNat) (ha : a.IsNorm) : a.usize = 0 ↔ a.val = 0 := by
  constructor
  · intro h0
    have : a.n = 0 := by have := a.usize_toNat; rw [h0] at this; simpa using this.symm
    rw [BigNat.val, this]; rfl
  · intro hv
    have := a.n_le_of_val_lt ha 0 (by rw [hv]; decide)
    exact USize.toNat_inj.mp (by rw [a.usize_toNat]; simp; omega)

public theorem chunksPadded_spec (a : BigNat) (ha : a.IsNorm) (len : Nat) (acc : Array UInt32) :
    (chunksPadded a len acc).toList = acc.toList ++ chunkListPad a.val len := by
  have hc := chunksLoop_spec a acc ha
  have hs : (chunksLoop a acc).size = acc.size + (chunkList a.val).length := by
    rw [← Array.length_toList, hc, List.length_append, Array.length_toList]
  unfold chunksPadded
  simp only [Array.toList_append, hc, hs, Array.toList_replicate, chunkListPad, List.append_assoc]
  congr 3
  omega

/-- Each entry `pows[j]` is the normalized number `10^(9 * 2^j)`. -/
@[expose] public def PowsInv (pows : Array BigNat) : Prop :=
  ∀ j (h : j < pows.size), pows[j].val = 10 ^ (9 * 2 ^ j) ∧ pows[j].IsNorm

public theorem decimalPows_spec (n fuel : Nat) (acc : Array BigNat) (hne : 0 < acc.size)
    (hacc : PowsInv acc) (hok : (decimalPows n fuel acc).ok) :
    PowsInv (decimalPows n fuel acc).get := by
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
        rw [Array.back!, getElem!_pos acc _ (by omega)]
      obtain ⟨hv, hn⟩ := hacc (acc.size - 1) (by omega)
      rw [← hb] at hv hn
      obtain ⟨mv, mn⟩ := val_mul acc.back! acc.back! hn hn hok1
      intro j hj
      rw [Array.size_push] at hj
      rw [Array.getElem_push]
      split
      · exact hacc j (by assumption)
      · have : j = acc.size - 1 + 1 := by omega
        subst this
        refine ⟨?_, mn⟩
        rw [mv, hv, ← Nat.pow_add, Nat.pow_succ]
        congr 1
        omega
    · exact fun _ => hacc

public theorem decimalPows_ok (n fuel : Nat) (acc : Array BigNat) (hne : 0 < acc.size)
    (hacc : PowsInv acc) : (decimalPows n fuel acc).ok := by
  induction fuel generalizing acc with
  | zero => trivial
  | succ fuel ih =>
    simp only [decimalPows]
    split
    · next h =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [Res.bind_ok]
      have hb : acc.back! = acc[acc.size - 1] := by
        rw [Array.back!, getElem!_pos acc _ (by omega)]
      obtain ⟨hv, hn⟩ := hacc (acc.size - 1) (by omega)
      rw [← hb] at hv hn
      have hok1 := mul_ok acc.back! acc.back! hn hn (by omega)
      refine ⟨hok1, ih _ (by simp) ?_⟩
      obtain ⟨mv, mn⟩ := val_mul acc.back! acc.back! hn hn hok1
      intro j hj
      rw [Array.size_push] at hj
      rw [Array.getElem_push]
      split
      · exact hacc j (by assumption)
      · have : j = acc.size - 1 + 1 := by omega
        subst this
        refine ⟨?_, mn⟩
        rw [mv, hv, ← Nat.pow_add, Nat.pow_succ]
        congr 1
        omega
    · trivial

public theorem chunksRec_spec (pows : Array BigNat) (hp : PowsInv pows) (i : Nat) :
    ∀ (a : BigNat) (len : Nat) (acc : Array UInt32), a.IsNorm →
    (chunksRec pows i a len acc).ok →
    (chunksRec pows i a len acc).get.toList = acc.toList ++ chunkListPad a.val len := by
  induction i with
  | zero => intro a len acc ha _; exact chunksPadded_spec a ha len acc
  | succ i ih =>
    intro a len acc ha
    simp only [chunksRec]
    split
    · next h =>
      simp only [Res.bind_get, Res.bind_ok]
      intro ⟨hok1, hok2⟩
      obtain ⟨pv, pn⟩ := hp i h.1
      obtain ⟨qv, rv, qn, rn⟩ := divMod_spec a pows[i] ha pn hok1
      have hdm : a.val = (divMod a pows[i]).get.1.val * 10 ^ (9 * 2 ^ i) +
          (divMod a pows[i]).get.2.val := by
        rw [qv, rv, pv]; exact (Nat.div_add_mod' _ _).symm
      have hr : (divMod a pows[i]).get.2.val < 10 ^ (9 * 2 ^ i) := by
        rw [rv, pv]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
      generalize (divMod a pows[i]).get = p at hdm hr qn rn hok2 ⊢
      revert hok2
      split
      · next hq =>
        intro hok2
        have : p.1.val = 0 := (usize_eq_zero_iff _ qn).mp (beq_iff_eq.mp hq)
        rw [ih _ _ _ rn hok2, hdm, this]; simp
      · next hq =>
        simp only [Res.bind_get, Res.bind_ok]
        intro ⟨hok2, hok3⟩
        have : p.1.val ≠ 0 := fun h' => hq (beq_iff_eq.mpr ((usize_eq_zero_iff _ qn).mpr h'))
        rw [ih _ _ _ qn hok3, ih _ _ _ rn hok2, hdm, chunkListPad_split _ (by omega) _ _ _ hr,
          List.append_assoc]
    · exact fun _ => chunksPadded_spec a ha len acc

public theorem chunksRec_ok (pows : Array BigNat) (hp : PowsInv pows) (i : Nat) :
    ∀ (a : BigNat) (len : Nat) (acc : Array UInt32), a.IsNorm →
    (2 * a.n + 8) * 8 ≤ maxBytes → (chunksRec pows i a len acc).ok := by
  induction i with
  | zero => intro a len acc _ _; trivial
  | succ i ih =>
    intro a len acc ha hfit
    simp only [chunksRec]
    split
    · next h =>
      simp only [Res.bind_ok]
      obtain ⟨-, pn⟩ := hp i h.1
      have hok1 := divMod_ok a pows[i] ha pn hfit
      obtain ⟨qv, rv, qn, rn⟩ := divMod_spec a pows[i] ha pn hok1
      have sq := BigNat.n_le_of_val_le a _ qn (by rw [qv]; exact Nat.div_le_self _ _)
      have sr := BigNat.n_le_of_val_le a _ rn (by rw [rv]; exact Nat.mod_le _ _)
      refine ⟨hok1, ?_⟩
      generalize (divMod a pows[i]).get = p at sq sr qn rn ⊢
      split
      · exact ih _ _ _ rn (by omega)
      · simp only [Res.bind_ok]
        exact ⟨ih _ _ _ rn (by omega), ih _ _ _ qn (by omega)⟩
    · trivial

/--
`toDecimal` produces the decimal representation, as `toString` does on `Nat`, unless it runs out of
memory.
-/
public theorem toDecimal_spec (a : BigNat) (ha : a.IsNorm) (hok : (toDecimal a).ok) :
    (toDecimal a).get.toList = Nat.toDigits 10 a.val := by
  revert hok
  unfold toDecimal
  split
  · intro _
    apply renderDecimal_spec
    rw [chunksLoop_spec a #[] ha]
    rfl
  · simp only [Res.bind_get, Res.bind_ok, Res.pure_get]
    intro ⟨hok1, hok2, _⟩
    apply renderDecimal_spec
    have hp := decimalPows_spec a.n 64 #[ofUInt64 1000000000] (by simp) (by
      intro j hj
      have : j = 0 := by simp at hj; omega
      subst this
      have := val_ofUInt64 1000000000
      exact ⟨this.1, this.2⟩) hok1
    rw [chunksRec_spec _ hp _ a 0 #[] ha hok2, chunkListPad_zero]
    rfl

/-- `toDecimal` does not run out of memory if twice `a` fits into `maxBytes`. -/
public theorem toDecimal_ok (a : BigNat) (ha : a.IsNorm) (hfit : (2 * a.n + 8) * 8 ≤ maxBytes) :
    (toDecimal a).ok := by
  unfold toDecimal
  split
  · trivial
  · simp only [Res.bind_ok, Res.pure_ok, and_true]
    have hinit : PowsInv #[ofUInt64 1000000000] := by
      intro j hj
      have : j = 0 := by simp at hj; omega
      subst this
      have := val_ofUInt64 1000000000
      exact ⟨this.1, this.2⟩
    have hok1 := decimalPows_ok a.n 64 #[ofUInt64 1000000000] (by simp) hinit
    have hp := decimalPows_spec a.n 64 #[ofUInt64 1000000000] (by simp) hinit hok1
    exact ⟨hok1, chunksRec_ok _ hp _ a 0 #[] ha hfit⟩


/-! ## Correctness of divide-and-conquer parsing -/

public theorem parsePows_spec (len fuel : Nat) (acc : Array BigNat) (hne : 0 < acc.size)
    (hacc : PowsInv acc) (hok : (parsePows len fuel acc).ok) :
    PowsInv (parsePows len fuel acc).get := by
  induction fuel generalizing acc with
  | zero => exact hacc
  | succ fuel ih =>
    revert hok
    simp only [parsePows]
    split
    · next h =>
      simp only [Res.bind_get, Res.bind_ok]
      intro ⟨hok1, hok2⟩
      refine ih _ (by simp) ?_ hok2
      have hb : acc.back! = acc[acc.size - 1] := by
        rw [Array.back!, getElem!_pos acc _ (by omega)]
      obtain ⟨hv, hn⟩ := hacc (acc.size - 1) (by omega)
      rw [← hb] at hv hn
      obtain ⟨mv, mn⟩ := val_mul acc.back! acc.back! hn hn hok1
      intro j hj
      rw [Array.size_push] at hj
      rw [Array.getElem_push]
      split
      · exact hacc j (by assumption)
      · have : j = acc.size - 1 + 1 := by omega
        subst this
        refine ⟨?_, mn⟩
        rw [mv, hv, ← Nat.pow_add, Nat.pow_succ]
        congr 1
        omega
    · exact fun _ => hacc

public theorem parsePows_ok (len fuel : Nat) (acc : Array BigNat) (hne : 0 < acc.size)
    (hacc : PowsInv acc) : (parsePows len fuel acc).ok := by
  induction fuel generalizing acc with
  | zero => trivial
  | succ fuel ih =>
    simp only [parsePows]
    split
    · next h =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [Res.bind_ok]
      have hb : acc.back! = acc[acc.size - 1] := by
        rw [Array.back!, getElem!_pos acc _ (by omega)]
      obtain ⟨hv, hn⟩ := hacc (acc.size - 1) (by omega)
      rw [← hb] at hv hn
      have hok1 := mul_ok acc.back! acc.back! hn hn (by omega)
      refine ⟨hok1, ih _ (by simp) ?_⟩
      obtain ⟨mv, mn⟩ := val_mul acc.back! acc.back! hn hn hok1
      intro j hj
      rw [Array.size_push] at hj
      rw [Array.getElem_push]
      split
      · exact hacc j (by assumption)
      · have : j = acc.size - 1 + 1 := by omega
        subst this
        refine ⟨?_, mn⟩
        rw [mv, hv, ← Nat.pow_add, Nat.pow_succ]
        congr 1
        omega
    · trivial

/-- The product of normalized numbers has at most the sum of their digit counts. -/
public theorem n_mul_le (a b : BigNat) (ha : a.IsNorm) (hb : b.IsNorm) (hok : (mul a b).ok) :
    (mul a b).get.n ≤ a.n + b.n := by
  obtain ⟨v, nm⟩ := val_mul a b ha hb hok
  refine (mul a b).get.n_le_of_val_lt nm _ ?_
  rw [v, Nat.mul_add, Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le a.val_lt (Nat.le_of_lt b.val_lt) (Nat.two_pow_pos _)

public theorem ofDigitsRec_spec (pows : Array BigNat) (hp : PowsInv pows) (b : ByteArray)
    (i : Nat) :
    ∀ lo len, lo + len ≤ b.size → AllDigits b lo len → (ofDigitsRec pows b i lo len).ok →
    (ofDigitsRec pows b i lo len).get.val = decRange b lo len ∧
      (ofDigitsRec pows b i lo len).get.IsNorm := by
  induction i with
  | zero => intro lo len hlen _ hok; exact ofDigits_spec b lo len hlen hok
  | succ i ih =>
    intro lo len hlen hd
    simp only [ofDigitsRec]
    split
    · next h =>
      split
      · next hl =>
        rw [Nat.shiftLeft_eq] at hl ⊢
        simp only [Res.bind_get, Res.bind_ok]
        intro ⟨hok1, hok2, hok3⟩
        obtain ⟨hv, hn⟩ := ih lo (len - 9 * 2 ^ i) (by omega) (fun k hk => hd k (by omega)) hok1
        obtain ⟨lv, ln⟩ := ih (lo + (len - 9 * 2 ^ i)) (9 * 2 ^ i) (by omega)
          (fun k hk => by rw [Nat.add_assoc]; exact hd _ (by omega)) hok2
        generalize (ofDigitsRec pows b i lo (len - 9 * 2 ^ i)).get = x at hv hn hok3 ⊢
        generalize (ofDigitsRec pows b i (lo + (len - 9 * 2 ^ i)) (9 * 2 ^ i)).get = y
          at lv ln hok3 ⊢
        obtain ⟨pv, pn⟩ := hp i h.1
        revert hok3
        split
        · simp only [Res.bind_get, Res.bind_ok]
          intro ⟨hok4, hok5⟩
          obtain ⟨mv, mn⟩ := val_mul x pows[i] hn pn hok4
          obtain ⟨av, an⟩ := val_add _ y hok5
          refine ⟨?_, an⟩
          rw [av, mv, hv, lv, pv]
          conv => rhs; rw [show len = (len - 9 * 2 ^ i) + 9 * 2 ^ i by omega]
          rw [decRange_add b lo _ _ (fun k hk => by rw [Nat.add_assoc]; exact hd _ (by omega))]
        · exact ofDigits_spec b lo len hlen
      · exact ih lo len hlen hd
    · exact ofDigits_spec b lo len hlen

/-- `ofDigitsRec` does not run out of memory if twice `len` fits into `maxBytes`. -/
public theorem ofDigitsRec_ok (pows : Array BigNat) (hp : PowsInv pows) (b : ByteArray)
    (i : Nat) :
    ∀ lo len, lo + len ≤ b.size → AllDigits b lo len → (len + 2) * 8 ≤ maxBytes →
    (ofDigitsRec pows b i lo len).ok := by
  induction i with
  | zero => intro lo len hlen _ hfit; exact ofDigits_ok b lo len hlen hfit
  | succ i ih =>
    intro lo len hlen hd hfit
    simp only [ofDigitsRec]
    split
    · next h =>
      split
      · next hl =>
        rw [Nat.shiftLeft_eq] at hl ⊢
        simp only [Res.bind_ok]
        have hd1 : AllDigits b lo (len - 9 * 2 ^ i) := fun k hk => hd k (by omega)
        have hd2 : AllDigits b (lo + (len - 9 * 2 ^ i)) (9 * 2 ^ i) :=
          fun k hk => by rw [Nat.add_assoc]; exact hd _ (by omega)
        have hok1 := ih lo (len - 9 * 2 ^ i) (by omega) hd1 (by omega)
        have hok2 := ih (lo + (len - 9 * 2 ^ i)) (9 * 2 ^ i) (by omega) hd2 (by omega)
        obtain ⟨-, hn⟩ := ofDigitsRec_spec pows hp b i lo _ (by omega) hd1 hok1
        obtain ⟨-, ln⟩ := ofDigitsRec_spec pows hp b i _ _ (by omega) hd2 hok2
        refine ⟨hok1, hok2, ?_⟩
        generalize (ofDigitsRec pows b i lo (len - 9 * 2 ^ i)).get = x at hn ⊢
        generalize (ofDigitsRec pows b i (lo + (len - 9 * 2 ^ i)) (9 * 2 ^ i)).get = y at ln ⊢
        obtain ⟨-, pn⟩ := hp i h.1
        split
        · next hs =>
          simp only [Res.bind_ok]
          have hok4 := mul_ok x pows[i] hn pn (by omega)
          have hm := n_mul_le x pows[i] hn pn hok4
          refine ⟨hok4, add_ok _ _ ?_⟩
          rcases Nat.le_total (mul x pows[i]).get.n y.n with h' | h'
          · rw [Nat.max_eq_right h']; omega
          · rw [Nat.max_eq_left h']; omega
        · exact ofDigits_ok b lo len hlen hfit
      · exact ih lo len hlen hd hfit
    · exact ofDigits_ok b lo len hlen hfit

public theorem parsePows_init : PowsInv #[ofUInt64 1000000000] := by
  intro j hj
  have : j = 0 := by simp at hj; omega
  subst this
  have := val_ofUInt64 1000000000
  exact ⟨this.1, this.2⟩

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
  · exact ofDigits_spec b lo len hlen
  · simp only [Res.bind_get, Res.bind_ok]
    intro ⟨hok1, hok2⟩
    have hp := parsePows_spec len 64 _ (by simp) parsePows_init hok1
    exact ofDigitsRec_spec _ hp b _ lo len hlen hd hok2

/-- `ofDigitsDC` does not run out of memory if twice `len` fits into `maxBytes`. -/
public theorem ofDigitsDC_ok (b : ByteArray) (lo len : Nat) (hlen : lo + len ≤ b.size)
    (hd : AllDigits b lo len) (hfit : (len + 2) * 8 ≤ maxBytes) : (ofDigitsDC b lo len).ok := by
  unfold ofDigitsDC
  split
  · exact ofDigits_ok b lo len hlen hfit
  · simp only [Res.bind_ok]
    have hok1 := parsePows_ok len 64 _ (by simp) parsePows_init
    have hp := parsePows_spec len 64 _ (by simp) parsePows_init hok1
    exact ⟨hok1, ofDigitsRec_ok _ hp b _ lo len hlen hd hfit⟩

end Nat.Big
