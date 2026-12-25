/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

prelude
public import Init.Data.Nat.Big.Ntt.Field
import all Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Wide

/-!
# Big natural numbers: number-theoretic transforms

The twiddle tables and the forward and inverse radix-4 transforms modulo one prime, for
`Init.Data.Nat.Big.Ntt`.
-/

set_option compiler.extract_closed false

namespace Lean.Runtime.Big

open BigNat

/-! ## Twiddle tables -/

/-- `t[s + j] := t[j] c` for `j < s`. -/
@[expose] public def twFill (p pinv c : UInt64) (t : BigNat) (s : USize) (hs : s.toNat + s.toNat ≤ t.n)
    (j : USize) : BigNat :=
  if h : j < s then
    have hj := USize.lt_iff_toNat_lt.mp h
    have e : (s + j).toNat = s.toNat + j.toNat :=
      toNat_add_of_lt_size (by have := t.n_lt_size'; omega)
    twFill p pinv c (t.set (s + j) (by omega) (red p (mont p pinv (t.get j (by omega)) c))) s
      (by simp only [n_set]; omega) (j + 1)
  else t
termination_by s.toNat - j.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

@[simp] public theorem n_twFill (p pinv c t s hs j) : (twFill p pinv c t s hs j).n = t.n := by
  fun_induction twFill p pinv c t s hs j <;> simp_all

/--
Fills `t[s, 2s)` from `t[0, s)` for `s = 2^l, 2^(l+1), …` while `2s ≤ t.n`, with the factor
`w^(2^(e - l))` at `s = 2^l`.
-/
@[expose] public def twLoop (p pinv w : UInt64) (e : Nat) (t : BigNat) (s : USize) (hs : 0 < s.toNat)
    (l : Nat) : BigNat :=
  if h : s.toNat + s.toNat ≤ t.n then
    have e2 : (s + s).toNat = s.toNat + s.toNat :=
      toNat_add_of_lt_size (by have := t.n_lt_size'; omega)
    twLoop p pinv w e (twFill p pinv (sqrN p pinv w (e - l)) t s h 0) (s + s) (by omega) (l + 1)
  else t
termination_by t.n - s.toNat
decreasing_by simp only [n_twFill]; omega

@[simp] public theorem n_twLoop (p pinv w e t s hs l) : (twLoop p pinv w e t s hs l).n = t.n := by
  fun_induction twLoop p pinv w e t s hs l <;> simp_all

/--
The twiddle table of length `half = L / 2` for the root `wL` of order `L = 2^k` (Montgomery
forms): `t[0] = one`, `t[s + j] = t[j] wL^(L / 4s)`.
-/
@[inline, expose] public def twTable (p pinv one wL : UInt64) (k : Nat) (half : USize)
    (h : half.toNat * 8 ≤ maxBytes) (h1 : 0 < half.toNat) : BigNat :=
  twLoop p pinv wL (k - 2) ((zeros half h).set 0 (by simp; omega) one) 1
    (by have := usize_lit_toNat' 1; omega) 0
where
  usize_lit_toNat' (k : Nat) : (1 : USize).toNat = 1 := by simp

/-! ## The forward transform -/

/-- The butterflies `(a[t], a[t + m]) ↦ (u + ζ v, u - ζ v)` for `t < hi`. -/
@[expose] public def fwdInner (p pinv z : UInt64) (a : BigNat) (m hi : USize)
    (hm : hi.toNat + m.toNat ≤ a.n) (t : USize) : BigNat :=
  if h : t < hi then
    have ht := USize.lt_iff_toNat_lt.mp h
    have e : (t + m).toNat = t.toNat + m.toNat :=
      toNat_add_of_lt_size (by have := a.n_lt_size'; omega)
    let p2 := p + p
    let u := red p2 (a.get t (by omega))
    let v := mont p pinv (a.get (t + m) (by omega)) z
    fwdInner p pinv z ((a.set t (by omega) (u + v)).set (t + m) (by simp only [n_set]; omega)
      (u - v + p2)) m hi (by simp only [n_set]; omega) (t + 1)
  else a
termination_by hi.toNat - t.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

@[simp] public theorem n_fwdInner (p pinv z a m hi hm t) : (fwdInner p pinv z a m hi hm t).n = a.n := by
  fun_induction fwdInner p pinv z a m hi hm t <;> simp_all

/-- One level on the blocks of length `2m` from `base`, block `j` with `tw[j]`. -/
@[expose] public def fwdBlocks (p pinv : UInt64) (a tw : BigNat) (m : USize) (hm : 0 < m.toNat)
    (hmn : m.toNat ≤ a.n) (base j : USize) (hb : base.toNat ≤ a.n) (_hj : j.toNat ≤ tw.n) : BigNat :=
  if h : base + m + m ≤ a.usize ∧ j < tw.usize then
    have e : (base + m).toNat = base.toNat + m.toNat := a.toNat_add_le (by omega)
    have e2 : (base + m + m).toNat = base.toNat + m.toNat + m.toNat := by
      rw [a.toNat_add_le (by rw [e]; omega), e]
    have h1 : base.toNat + m.toNat + m.toNat ≤ a.n := by rw [← e2]; exact a.toNat_of_le_usize h.1
    have h2 : j.toNat < tw.n := tw.toNat_of_lt_usize h.2
    fwdBlocks p pinv (fwdInner p pinv (tw.get j h2) a m (base + m) (by omega) base) tw m hm
      (by simp only [n_fwdInner]; omega) (base + m + m) (j + 1) (by simp only [n_fwdInner]; omega)
      (by rw [toNat_succ_of_lt_size (by have := tw.n_lt_size'; omega)]; omega)
  else a
termination_by a.n - base.toNat
decreasing_by simp only [n_fwdInner]; omega

@[simp] public theorem n_fwdBlocks (p pinv a tw m hm hmn base j hb hj) :
    (fwdBlocks p pinv a tw m hm hmn base j hb hj).n = a.n := by
  fun_induction fwdBlocks p pinv a tw m hm hmn base j hb hj <;> simp_all

/--
Two levels of butterflies on the quarters `a[t], a[t + h], a[t + 2h], a[t + 3h]` for `t < hi`,
with the twiddle `z` of the block and `z0`, `z1` of its halves.
-/
@[expose] public def fwd4Inner (p pinv z z0 z1 : UInt64) (a : BigNat) (h hi : USize)
    (hh : hi.toNat + h.toNat + h.toNat + h.toNat ≤ a.n) (t : USize) : BigNat :=
  if ht : t < hi then
    have ht := USize.lt_iff_toNat_lt.mp ht
    have e1 : (t + h).toNat = t.toNat + h.toNat :=
      toNat_add_of_lt_size (by have := a.n_lt_size'; omega)
    have e2 : (t + h + h).toNat = t.toNat + h.toNat + h.toNat := by
      rw [toNat_add_of_lt_size (by have := a.n_lt_size'; omega), e1]
    have e3 : (t + h + h + h).toNat = t.toNat + h.toNat + h.toNat + h.toNat := by
      rw [toNat_add_of_lt_size (by have := a.n_lt_size'; omega), e2]
    let p2 := p + p
    let a0 := a.get t (by omega)
    let a1 := a.get (t + h) (by omega)
    let a2 := a.get (t + h + h) (by omega)
    let a3 := a.get (t + h + h + h) (by omega)
    let u := red p2 a0
    let v := mont p pinv a2 z
    let b0 := u + v
    let b2 := u - v + p2
    let u' := red p2 a1
    let v' := mont p pinv a3 z
    let b1 := u' + v'
    let b3 := u' - v' + p2
    let x := red p2 b0
    let y := mont p pinv b1 z0
    let x' := red p2 b2
    let y' := mont p pinv b3 z1
    fwd4Inner p pinv z z0 z1 ((((a.set t (by omega) (x + y)).set (t + h) (by simp only [n_set]; omega)
      (x - y + p2)).set (t + h + h) (by simp only [n_set]; omega) (x' + y')).set (t + h + h + h)
      (by simp only [n_set]; omega) (x' - y' + p2)) h hi (by simp only [n_set]; omega) (t + 1)
  else a
termination_by hi.toNat - t.toNat
decreasing_by rw [toNat_succ_of_lt ht]; omega

@[simp] public theorem n_fwd4Inner (p pinv z z0 z1 a h hi hh t) :
    (fwd4Inner p pinv z z0 z1 a h hi hh t).n = a.n := by
  fun_induction fwd4Inner p pinv z z0 z1 a h hi hh t <;> simp_all

/-- Two levels on the blocks of length `4h` from `base`, block `j`. -/
@[expose] public def fwd4Blocks (p pinv : UInt64) (a tw : BigNat) (h : USize) (hh : 0 < h.toNat)
    (hhn : h.toNat ≤ a.n) (base j : USize) (hb : base.toNat ≤ a.n) (hj : j.toNat ≤ tw.n) : BigNat :=
  if hc : base + h + h + h + h ≤ a.usize ∧ j + j + 1 < tw.usize then
    have e : (base + h).toNat = base.toNat + h.toNat := a.toNat_add_le (by omega)
    have e2 : (base + h + h).toNat = base.toNat + h.toNat + h.toNat := by
      rw [a.toNat_add_le (by rw [e]; omega), e]
    have e3 : (base + h + h + h).toNat = base.toNat + h.toNat + h.toNat + h.toNat := by
      rw [a.toNat_add_le (by rw [e2]; omega), e2]
    have e4 : (base + h + h + h + h).toNat = base.toNat + h.toNat + h.toNat + h.toNat + h.toNat := by
      rw [a.toNat_add_le (by rw [e3]; omega), e3]
    have h1 : base.toNat + h.toNat + h.toNat + h.toNat + h.toNat ≤ a.n := by
      rw [← e4]; exact a.toNat_of_le_usize hc.1
    have ej : (j + j).toNat = j.toNat + j.toNat := tw.toNat_add_le (by omega)
    have ej1 : (j + j + 1).toNat = j.toNat + j.toNat + 1 := by
      rw [toNat_succ_of_lt_size (by have := tw.n_lt_size'; omega), ej]
    have h2 : j.toNat + j.toNat + 1 < tw.n := by rw [← ej1]; exact tw.toNat_of_lt_usize hc.2
    fwd4Blocks p pinv (fwd4Inner p pinv (tw.get j (by omega)) (tw.get (j + j) (by omega))
      (tw.get (j + j + 1) (by omega)) a h (base + h) (by omega) base) tw h hh
      (by simp only [n_fwd4Inner]; omega) (base + h + h + h + h) (j + 1)
      (by simp only [n_fwd4Inner]; omega)
      (by rw [toNat_succ_of_lt_size (by have := tw.n_lt_size'; omega)]; omega)
  else a
termination_by a.n - base.toNat
decreasing_by simp only [n_fwd4Inner]; omega

@[simp] public theorem n_fwd4Blocks (p pinv a tw h hh hhn base j hb hj) :
    (fwd4Blocks p pinv a tw h hh hhn base j hb hj).n = a.n := by
  fun_induction fwd4Blocks p pinv a tw h hh hhn base j hb hj <;> simp_all

/-- The last two levels: blocks of length `4` from `t`, block `j`. -/
@[expose] public def fwd4Last (p pinv : UInt64) (a tw : BigNat) (t j : USize) (ht : t.toNat ≤ a.n)
    (hj : j.toNat ≤ tw.n) : BigNat :=
  if hc : t + 4 ≤ a.usize ∧ j + j + 1 < tw.usize then
    have e4' : (t + 4).toNat = t.toNat + 4 := by
      rw [a.toNat_add_le (by rw [usize_four_toNat]; omega), usize_four_toNat]
    have ej' : (j + j).toNat = j.toNat + j.toNat := tw.toNat_add_le (by omega)
    have ej1' : (j + j + 1).toNat = j.toNat + j.toNat + 1 := by
      rw [toNat_succ_of_lt_size (by have := tw.n_lt_size'; omega), ej']
    have hb : t.toNat + 4 ≤ a.n ∧ j.toNat + j.toNat + 1 < tw.n :=
      ⟨by rw [← e4']; exact a.toNat_of_le_usize hc.1, by rw [← ej1']; exact tw.toNat_of_lt_usize hc.2⟩
    have e1 : (t + 1).toNat = t.toNat + 1 := toNat_succ_of_lt_size (by have := a.n_lt_size'; omega)
    have e2 : (t + 1 + 1).toNat = t.toNat + 2 := by
      rw [toNat_succ_of_lt_size (by have := a.n_lt_size'; omega), e1]
    have e3 : (t + 1 + 1 + 1).toNat = t.toNat + 3 := by
      rw [toNat_succ_of_lt_size (by have := a.n_lt_size'; omega), e2]
    have e4 : (t + 1 + 1 + 1 + 1).toNat = t.toNat + 4 := by
      rw [toNat_succ_of_lt_size (by have := a.n_lt_size'; omega), e3]
    have ej : (j + j).toNat = j.toNat + j.toNat :=
      toNat_add_of_lt_size (by have := tw.n_lt_size'; omega)
    have ej1 : (j + j + 1).toNat = j.toNat + j.toNat + 1 := by
      rw [toNat_succ_of_lt_size (by have := tw.n_lt_size'; omega), ej]
    let z := tw.get j (by omega)
    let z0 := tw.get (j + j) (by omega)
    let z1 := tw.get (j + j + 1) (by omega)
    let p2 := p + p
    let a0 := a.get t (by omega)
    let a1 := a.get (t + 1) (by omega)
    let a2 := a.get (t + 1 + 1) (by omega)
    let a3 := a.get (t + 1 + 1 + 1) (by omega)
    let u := red p2 a0
    let v := mont p pinv a2 z
    let b0 := u + v
    let b2 := u - v + p2
    let u' := red p2 a1
    let v' := mont p pinv a3 z
    let b1 := u' + v'
    let b3 := u' - v' + p2
    let x := red p2 b0
    let y := mont p pinv b1 z0
    let x' := red p2 b2
    let y' := mont p pinv b3 z1
    fwd4Last p pinv ((((a.set t (by omega) (x + y)).set (t + 1) (by simp only [n_set]; omega)
      (x - y + p2)).set (t + 1 + 1) (by simp only [n_set]; omega) (x' + y')).set (t + 1 + 1 + 1)
      (by simp only [n_set]; omega) (x' - y' + p2)) tw (t + 1 + 1 + 1 + 1) (j + 1)
      (by simp only [n_set]; omega)
      (by rw [toNat_succ_of_lt_size (by have := tw.n_lt_size'; omega)]; omega)
  else a
termination_by a.n - t.toNat
decreasing_by simp only [n_set]; omega

@[simp] public theorem n_fwd4Last (p pinv a tw t j ht hj) : (fwd4Last p pinv a tw t j ht hj).n = a.n := by
  fun_induction fwd4Last p pinv a tw t j ht hj <;> simp_all

/-- The levels with blocks of length at most `2m`, two at a time. -/
@[expose] public def fwdLevels (p pinv : UInt64) (a tw : BigNat) (m : USize) : BigNat :=
  if hmn : m.toNat ≤ a.n then
    if h2 : m = 2 then fwd4Last p pinv a tw 0 0 (by simp) (by simp)
    else if h1 : m = 1 then
      fwdBlocks p pinv a tw 1 (by simp) (by rw [← h1]; exact hmn) 0 0 (by simp) (by simp)
    else if hm : 2 < m.toNat then
      have e : (m >>> 1).toNat = m.toNat / 2 := usize_shr_toNat m 1 (by decide)
      have e2 : (m >>> 2).toNat = m.toNat / 4 := usize_shr_toNat m 2 (by decide)
      fwdLevels p pinv (fwd4Blocks p pinv a tw (m >>> 1) (by omega) (by omega) 0 0 (by simp) (by simp))
        tw (m >>> 2)
    else a
  else a
termination_by m.toNat
decreasing_by omega

@[simp] public theorem n_fwdLevels (p pinv a tw m) : (fwdLevels p pinv a tw m).n = a.n := by
  fun_induction fwdLevels p pinv a tw m <;> simp_all

/--
The levels with blocks of length at most `2m`, after one level on the blocks of length `2m` when
`one`: so that an odd number of levels ends in `fwd4Last` rather than in a level on blocks of `2`.
-/
@[inline, expose] public def fwdTop (p pinv : UInt64) (a tw : BigNat) (m : USize) (one : Bool) : BigNat :=
  if h : one = true ∧ 0 < m.toNat ∧ m.toNat ≤ a.n then
    fwdLevels p pinv (fwdBlocks p pinv a tw m h.2.1 h.2.2 0 0 (by simp) (by simp)) tw (m >>> 1)
  else fwdLevels p pinv a tw m

@[simp] public theorem n_fwdTop (p pinv a tw m one) : (fwdTop p pinv a tw m one).n = a.n := by
  simp only [fwdTop]; split <;> simp

/-! ## The inverse transform -/

/-- The inverse butterflies `(a[t], a[t + m]) ↦ (u + v, (u - v) ζ⁻¹)` for `t < hi`. -/
@[expose] public def invInner (p pinv z : UInt64) (a : BigNat) (m hi : USize)
    (hm : hi.toNat + m.toNat ≤ a.n) (t : USize) : BigNat :=
  if h : t < hi then
    have ht := USize.lt_iff_toNat_lt.mp h
    have e : (t + m).toNat = t.toNat + m.toNat :=
      toNat_add_of_lt_size (by have := a.n_lt_size'; omega)
    let p2 := p + p
    let u := a.get t (by omega)
    let v := a.get (t + m) (by omega)
    invInner p pinv z ((a.set t (by omega) (red p2 (u + v))).set (t + m) (by simp only [n_set]; omega)
      (mont p pinv (u - v + p2) z)) m hi (by simp only [n_set]; omega) (t + 1)
  else a
termination_by hi.toNat - t.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

@[simp] public theorem n_invInner (p pinv z a m hi hm t) : (invInner p pinv z a m hi hm t).n = a.n := by
  fun_induction invInner p pinv z a m hi hm t <;> simp_all

/-- One level on the blocks of length `2m` from `base`, block `j` with `tw[j]`. -/
@[expose] public def invBlocks (p pinv : UInt64) (a tw : BigNat) (m : USize) (hm : 0 < m.toNat)
    (hmn : m.toNat ≤ a.n) (base j : USize) (hb : base.toNat ≤ a.n) (_hj : j.toNat ≤ tw.n) : BigNat :=
  if h : base + m + m ≤ a.usize ∧ j < tw.usize then
    have e : (base + m).toNat = base.toNat + m.toNat := a.toNat_add_le (by omega)
    have e2 : (base + m + m).toNat = base.toNat + m.toNat + m.toNat := by
      rw [a.toNat_add_le (by rw [e]; omega), e]
    have h1 : base.toNat + m.toNat + m.toNat ≤ a.n := by rw [← e2]; exact a.toNat_of_le_usize h.1
    have h2 : j.toNat < tw.n := tw.toNat_of_lt_usize h.2
    invBlocks p pinv (invInner p pinv (tw.get j h2) a m (base + m) (by omega) base) tw m hm
      (by simp only [n_invInner]; omega) (base + m + m) (j + 1) (by simp only [n_invInner]; omega)
      (by rw [toNat_succ_of_lt_size (by have := tw.n_lt_size'; omega)]; omega)
  else a
termination_by a.n - base.toNat
decreasing_by simp only [n_invInner]; omega

@[simp] public theorem n_invBlocks (p pinv a tw m hm hmn base j hb hj) :
    (invBlocks p pinv a tw m hm hmn base j hb hj).n = a.n := by
  fun_induction invBlocks p pinv a tw m hm hmn base j hb hj <;> simp_all

/-- Undoes two levels on the quarters `a[t], a[t + h], a[t + 2h], a[t + 3h]` for `t < hi`. -/
@[expose] public def inv4Inner (p pinv z z0 z1 : UInt64) (a : BigNat) (h hi : USize)
    (hh : hi.toNat + h.toNat + h.toNat + h.toNat ≤ a.n) (t : USize) : BigNat :=
  if ht : t < hi then
    have ht := USize.lt_iff_toNat_lt.mp ht
    have e1 : (t + h).toNat = t.toNat + h.toNat :=
      toNat_add_of_lt_size (by have := a.n_lt_size'; omega)
    have e2 : (t + h + h).toNat = t.toNat + h.toNat + h.toNat := by
      rw [toNat_add_of_lt_size (by have := a.n_lt_size'; omega), e1]
    have e3 : (t + h + h + h).toNat = t.toNat + h.toNat + h.toNat + h.toNat := by
      rw [toNat_add_of_lt_size (by have := a.n_lt_size'; omega), e2]
    let p2 := p + p
    let c0 := a.get t (by omega)
    let c1 := a.get (t + h) (by omega)
    let c2 := a.get (t + h + h) (by omega)
    let c3 := a.get (t + h + h + h) (by omega)
    let b0 := red p2 (c0 + c1)
    let b1 := mont p pinv (c0 - c1 + p2) z0
    let b2 := red p2 (c2 + c3)
    let b3 := mont p pinv (c2 - c3 + p2) z1
    inv4Inner p pinv z z0 z1 ((((a.set t (by omega) (red p2 (b0 + b2))).set (t + h)
      (by simp only [n_set]; omega) (red p2 (b1 + b3))).set (t + h + h) (by simp only [n_set]; omega)
      (mont p pinv (b0 - b2 + p2) z)).set (t + h + h + h) (by simp only [n_set]; omega)
      (mont p pinv (b1 - b3 + p2) z)) h hi (by simp only [n_set]; omega) (t + 1)
  else a
termination_by hi.toNat - t.toNat
decreasing_by rw [toNat_succ_of_lt ht]; omega

@[simp] public theorem n_inv4Inner (p pinv z z0 z1 a h hi hh t) :
    (inv4Inner p pinv z z0 z1 a h hi hh t).n = a.n := by
  fun_induction inv4Inner p pinv z z0 z1 a h hi hh t <;> simp_all

/-- Two levels on the blocks of length `4h` from `base`, block `j`. -/
@[expose] public def inv4Blocks (p pinv : UInt64) (a tw : BigNat) (h : USize) (hh : 0 < h.toNat)
    (hhn : h.toNat ≤ a.n) (base j : USize) (hb : base.toNat ≤ a.n) (hj : j.toNat ≤ tw.n) : BigNat :=
  if hc : base + h + h + h + h ≤ a.usize ∧ j + j + 1 < tw.usize then
    have e : (base + h).toNat = base.toNat + h.toNat := a.toNat_add_le (by omega)
    have e2 : (base + h + h).toNat = base.toNat + h.toNat + h.toNat := by
      rw [a.toNat_add_le (by rw [e]; omega), e]
    have e3 : (base + h + h + h).toNat = base.toNat + h.toNat + h.toNat + h.toNat := by
      rw [a.toNat_add_le (by rw [e2]; omega), e2]
    have e4 : (base + h + h + h + h).toNat = base.toNat + h.toNat + h.toNat + h.toNat + h.toNat := by
      rw [a.toNat_add_le (by rw [e3]; omega), e3]
    have h1 : base.toNat + h.toNat + h.toNat + h.toNat + h.toNat ≤ a.n := by
      rw [← e4]; exact a.toNat_of_le_usize hc.1
    have ej : (j + j).toNat = j.toNat + j.toNat := tw.toNat_add_le (by omega)
    have ej1 : (j + j + 1).toNat = j.toNat + j.toNat + 1 := by
      rw [toNat_succ_of_lt_size (by have := tw.n_lt_size'; omega), ej]
    have h2 : j.toNat + j.toNat + 1 < tw.n := by rw [← ej1]; exact tw.toNat_of_lt_usize hc.2
    inv4Blocks p pinv (inv4Inner p pinv (tw.get j (by omega)) (tw.get (j + j) (by omega))
      (tw.get (j + j + 1) (by omega)) a h (base + h) (by omega) base) tw h hh
      (by simp only [n_inv4Inner]; omega) (base + h + h + h + h) (j + 1)
      (by simp only [n_inv4Inner]; omega)
      (by rw [toNat_succ_of_lt_size (by have := tw.n_lt_size'; omega)]; omega)
  else a
termination_by a.n - base.toNat
decreasing_by simp only [n_inv4Inner]; omega

@[simp] public theorem n_inv4Blocks (p pinv a tw h hh hhn base j hb hj) :
    (inv4Blocks p pinv a tw h hh hhn base j hb hj).n = a.n := by
  fun_induction inv4Blocks p pinv a tw h hh hhn base j hb hj <;> simp_all

/-- Undoes the first two levels: blocks of length `4` from `t`, block `j`. -/
@[expose] public def inv4First (p pinv : UInt64) (a tw : BigNat) (t j : USize) (ht : t.toNat ≤ a.n)
    (hj : j.toNat ≤ tw.n) : BigNat :=
  if hc : t + 4 ≤ a.usize ∧ j + j + 1 < tw.usize then
    have e4' : (t + 4).toNat = t.toNat + 4 := by
      rw [a.toNat_add_le (by rw [usize_four_toNat]; omega), usize_four_toNat]
    have ej' : (j + j).toNat = j.toNat + j.toNat := tw.toNat_add_le (by omega)
    have ej1' : (j + j + 1).toNat = j.toNat + j.toNat + 1 := by
      rw [toNat_succ_of_lt_size (by have := tw.n_lt_size'; omega), ej']
    have hb : t.toNat + 4 ≤ a.n ∧ j.toNat + j.toNat + 1 < tw.n :=
      ⟨by rw [← e4']; exact a.toNat_of_le_usize hc.1, by rw [← ej1']; exact tw.toNat_of_lt_usize hc.2⟩
    have e1 : (t + 1).toNat = t.toNat + 1 := toNat_succ_of_lt_size (by have := a.n_lt_size'; omega)
    have e2 : (t + 1 + 1).toNat = t.toNat + 2 := by
      rw [toNat_succ_of_lt_size (by have := a.n_lt_size'; omega), e1]
    have e3 : (t + 1 + 1 + 1).toNat = t.toNat + 3 := by
      rw [toNat_succ_of_lt_size (by have := a.n_lt_size'; omega), e2]
    have e4 : (t + 1 + 1 + 1 + 1).toNat = t.toNat + 4 := by
      rw [toNat_succ_of_lt_size (by have := a.n_lt_size'; omega), e3]
    have ej : (j + j).toNat = j.toNat + j.toNat :=
      toNat_add_of_lt_size (by have := tw.n_lt_size'; omega)
    have ej1 : (j + j + 1).toNat = j.toNat + j.toNat + 1 := by
      rw [toNat_succ_of_lt_size (by have := tw.n_lt_size'; omega), ej]
    let z := tw.get j (by omega)
    let z0 := tw.get (j + j) (by omega)
    let z1 := tw.get (j + j + 1) (by omega)
    let p2 := p + p
    let c0 := a.get t (by omega)
    let c1 := a.get (t + 1) (by omega)
    let c2 := a.get (t + 1 + 1) (by omega)
    let c3 := a.get (t + 1 + 1 + 1) (by omega)
    let b0 := red p2 (c0 + c1)
    let b1 := mont p pinv (c0 - c1 + p2) z0
    let b2 := red p2 (c2 + c3)
    let b3 := mont p pinv (c2 - c3 + p2) z1
    inv4First p pinv ((((a.set t (by omega) (red p2 (b0 + b2))).set (t + 1)
      (by simp only [n_set]; omega) (red p2 (b1 + b3))).set (t + 1 + 1) (by simp only [n_set]; omega)
      (mont p pinv (b0 - b2 + p2) z)).set (t + 1 + 1 + 1) (by simp only [n_set]; omega)
      (mont p pinv (b1 - b3 + p2) z)) tw (t + 1 + 1 + 1 + 1) (j + 1)
      (by simp only [n_set]; omega)
      (by rw [toNat_succ_of_lt_size (by have := tw.n_lt_size'; omega)]; omega)
  else a
termination_by a.n - t.toNat
decreasing_by simp only [n_set]; omega

@[simp] public theorem n_inv4First (p pinv a tw t j ht hj) : (inv4First p pinv a tw t j ht hj).n = a.n := by
  fun_induction inv4First p pinv a tw t j ht hj <;> simp_all

/-- Undoes the levels with blocks of length more than `m`, two at a time, from `m = 1`. -/
@[expose] public def invLevels (p pinv : UInt64) (a tw : BigNat) (m : USize) (hm : 0 < m.toNat) :
    BigNat :=
  if h4 : m.toNat + m.toNat + m.toNat + m.toNat ≤ a.n then
    have e2 : (m + m).toNat = m.toNat + m.toNat := a.toNat_add_le (by omega)
    have e3 : (m + m + m).toNat = m.toNat + m.toNat + m.toNat := by
      rw [a.toNat_add_le (by rw [e2]; omega), e2]
    have e4 : (m + m + m + m).toNat = m.toNat + m.toNat + m.toNat + m.toNat := by
      rw [a.toNat_add_le (by rw [e3]; omega), e3]
    invLevels p pinv (if m = 1 then inv4First p pinv a tw 0 0 (by simp) (by simp)
      else inv4Blocks p pinv a tw m hm (by omega) 0 0 (by simp) (by simp)) tw
      (m + m + m + m) (by omega)
  else if h2 : m.toNat + m.toNat ≤ a.n then
    invBlocks p pinv a tw m hm (by omega) 0 0 (by simp) (by simp)
  else a
termination_by a.n - m.toNat
decreasing_by split <;> simp only [n_inv4First, n_inv4Blocks] <;> omega

@[simp] public theorem n_invLevels (p pinv a tw m hm) : (invLevels p pinv a tw m hm).n = a.n := by
  fun_induction invLevels p pinv a tw m hm <;> (try split) <;> simp_all

end Lean.Runtime.Big
