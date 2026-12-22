/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Ullrich, Kim Morrison
-/
module

prelude
public import Init.Data.Nat.Big.Word
import all Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Wide

/-!
# Big natural numbers: linear operations

Comparison, addition, subtraction, shifts, bitwise operations, operations with a single digit and
bit queries on whole `BigNat`s, each one pass over the digits into a fresh buffer.
-/

set_option compiler.extract_closed false

namespace Lean.Runtime.Big

open BigNat

/-! ## Comparison -/

/-- Compares the low `i` digits of `a` and `b`, which must both have at least `i` digits. -/
@[expose] public def cmpLoop (a b : BigNat) (i : USize) (ha : i.toNat ≤ a.n) (hb : i.toNat ≤ b.n) : Ordering :=
  if h : 0 < i.toNat then
    let x := a.get (i - 1) (by rw [toNat_pred h]; omega)
    let y := b.get (i - 1) (by rw [toNat_pred h]; omega)
    if x != y then (if x < y then .lt else .gt)
    else cmpLoop a b (i - 1) (by rw [toNat_pred h]; omega) (by rw [toNat_pred h]; omega)
  else .eq
termination_by i.toNat
decreasing_by rw [toNat_pred h]; omega

/-- Compares normalized `BigNat`s. -/
@[expose] public def cmp (a b : BigNat) : Ordering :=
  let la := a.usize
  let lb := b.usize
  if h : la = lb then
    cmpLoop a b la a.usize_le (by simp only [la, lb] at h ⊢; rw [h]; exact b.usize_le)
  else if la < lb then .lt else .gt

/-! ## Addition -/

@[expose] public def addTail (a : BigNat) (la i : USize) (hla : la.toNat = a.n) (k : UInt64) (c : BigNat)
    (hc : a.n < c.n) (hi : i.toNat ≤ la.toNat) : BigNat :=
  if h : i < la then
    have hi' := USize.lt_iff_toNat_lt.mp h
    let p := addc (a.get i (by omega)) 0 k
    addTail a la (i+1) hla p.2 (c.set i (by omega) p.1) (by simp; omega)
      (by rw [toNat_succ_of_lt h]; omega)
  else c.set i (by have := not_lt_toNat h; omega) k
termination_by la.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

@[expose] public def addLoop (a b : BigNat) (la lb i : USize) (hla : la.toNat = a.n) (hlb : lb.toNat = b.n)
    (hab : b.n ≤ a.n) (k : UInt64) (c : BigNat) (hc : a.n < c.n) (hi : i.toNat ≤ lb.toNat) : BigNat :=
  if h : i < lb then
    have hi' := USize.lt_iff_toNat_lt.mp h
    let p := addc (a.get i (by omega)) (b.get i (by omega)) k
    addLoop a b la lb (i+1) hla hlb hab p.2 (c.set i (by omega) p.1)
      (by simp; omega) (by rw [toNat_succ_of_lt h]; omega)
  else addTail a la i hla k c hc (by have := not_lt_toNat h; omega)
termination_by lb.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

/-- `a + b` for `b.n ≤ a.n`, with `a.n + 1` digits (not normalized). -/
@[expose] public def addCore (a b : BigNat) (hab : b.n ≤ a.n) (h : (a.n + 1) * 8 ≤ maxBytes) : BigNat :=
  addLoop a b a.usize b.usize 0 (usize_toNat a) (usize_toNat b) hab 0
    (zeros (a.usize + 1) (by rw [usize_succ_toNat]; exact h))
    (by rw [n_zeros, usize_succ_toNat]; omega) (by simp)

/-- `a + b`; aborts if the result would exceed `maxBytes`. -/
@[expose] public def add (a b : BigNat) : Res BigNat :=
  if hab : b.n ≤ a.n then
    if h : (a.n + 1) * 8 ≤ maxBytes then pure (addCore a b hab h).normalize else Res.oom ()
  else
    if h : (b.n + 1) * 8 ≤ maxBytes then pure (addCore b a (by omega) h).normalize
    else Res.oom ()

/-! ## Subtraction -/

@[expose] public def subTail (a : BigNat) (la i : USize) (hla : la.toNat = a.n) (k : UInt64) (c : BigNat)
    (hc : a.n ≤ c.n) (_hi : i.toNat ≤ la.toNat) : BigNat :=
  if h : i < la then
    have hi' := USize.lt_iff_toNat_lt.mp h
    let p := subb (a.get i (by omega)) 0 k
    subTail a la (i+1) hla p.2 (c.set i (by omega) p.1) (by simp; omega)
      (by rw [toNat_succ_of_lt h]; omega)
  else c
termination_by la.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

@[expose] public def subLoop (a b : BigNat) (la lb i : USize) (hla : la.toNat = a.n) (hlb : lb.toNat = b.n)
    (hab : b.n ≤ a.n) (k : UInt64) (c : BigNat) (hc : a.n ≤ c.n) (hi : i.toNat ≤ lb.toNat) : BigNat :=
  if h : i < lb then
    have hi' := USize.lt_iff_toNat_lt.mp h
    let p := subb (a.get i (by omega)) (b.get i (by omega)) k
    subLoop a b la lb (i+1) hla hlb hab p.2 (c.set i (by omega) p.1)
      (by simp; omega) (by rw [toNat_succ_of_lt h]; omega)
  else subTail a la i hla k c hc (by have := not_lt_toNat h; omega)
termination_by lb.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

/-- `a - b` for `b.n ≤ a.n` (meaningful for `b ≤ a`), with `a.n` digits (not normalized). -/
@[expose] public def subCore (a b : BigNat) (hab : b.n ≤ a.n) : BigNat :=
  subLoop a b a.usize b.usize 0 (usize_toNat a) (usize_toNat b) hab 0
    (zeros a.usize (by rw [usize_toNat]; exact a.n_le)) (by rw [n_zeros, usize_toNat]; omega)
    (by simp)

/-- `a - b`, truncated at `0`. -/
@[expose] public def sub (a b : BigNat) : BigNat :=
  if cmp a b == .lt then empty
  else if hab : b.n ≤ a.n then (subCore a b hab).normalize else empty

/-! ## Shifts -/

/-- `c[q + i] := a[i]` for `i < la`. -/
@[expose] public def copyLoop (a : BigNat) (la q i : USize) (hla : la.toNat = a.n) (c : BigNat)
    (hc : q.toNat + la.toNat ≤ c.n) (_hi : i.toNat ≤ la.toNat) : BigNat :=
  if h : i < la then
    have hi' := USize.lt_iff_toNat_lt.mp h
    have hqi : (q + i).toNat = q.toNat + i.toNat := toNat_add_of_lt_size (by
      have := c.n_lt_size; omega)
    copyLoop a la q (i+1) hla (c.set (q + i) (by omega) (a.get i (by omega))) (by simp; omega)
      (by rw [toNat_succ_of_lt h]; omega)
  else c
termination_by la.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

/-- `c[q + i] := a[i] << s | a[i-1] >> (64 - s)` for `i ≤ la`, for `0 < s < 64`. -/
@[expose] public def shlLoop (a : BigNat) (la q : USize) (s : UInt64) (i : USize) (hla : la.toNat = a.n) (prev : UInt64)
    (c : BigNat) (hc : q.toNat + la.toNat < c.n) (_hi : i.toNat ≤ la.toNat) : BigNat :=
  if h : i < la then
    have hi' := USize.lt_iff_toNat_lt.mp h
    have hqi : (q + i).toNat = q.toNat + i.toNat := toNat_add_of_lt_size (by
      have := c.n_lt_size; omega)
    let x := a.get i (by omega)
    shlLoop a la q s (i+1) hla x (c.set (q + i) (by omega) ((x <<< s) ||| (prev >>> (64 - s))))
      (by simp; omega) (by rw [toNat_succ_of_lt h]; omega)
  else
    have hql : (q + la).toNat = q.toNat + la.toNat := toNat_add_of_lt_size (by
      have := c.n_lt_size; omega)
    c.set (q + la) (by omega) (prev >>> (64 - s))
termination_by la.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

/-- `a * 2^sh`; aborts if the result would exceed `maxBytes`. -/
@[expose] public def shiftLeft (a : BigNat) (sh : USize) : Res BigNat :=
  let q := sh >>> 6
  let s := (sh &&& 63).toUInt64
  if h : (a.n + q.toNat + 1) * 8 ≤ maxBytes then
    have hq : (a.usize + q + 1).toNat = a.n + q.toNat + 1 := by
      have := maxBytes_lt
      have h1 : (a.usize + q).toNat = a.n + q.toNat := by
        rw [toNat_add_of_lt_size (by rw [usize_toNat]; omega), usize_toNat]
      rw [toNat_succ_of_lt_size (by rw [h1]; omega), h1]
    let c := zeros (a.usize + q + 1) (by rw [hq]; exact h)
    have hc : c.n = a.n + q.toNat + 1 := by simp only [c, n_zeros, hq]
    pure (if s == 0 then copyLoop a a.usize q 0 (usize_toNat a) c (by rw [hc, usize_toNat]; omega)
        (by simp)
      else shlLoop a a.usize q s 0 (usize_toNat a) 0 c (by rw [hc, usize_toNat]; omega)
        (by simp)).normalize
  else Res.oom ()

/-- `c[i] := a[q + i]` for `i < n`. -/
@[expose] public def copyDown (a : BigNat) (q n : USize) (hqn : q.toNat + n.toNat ≤ a.n) (i : USize) (c : BigNat)
    (hc : n.toNat ≤ c.n) (_hi : i.toNat ≤ n.toNat) : BigNat :=
  if h : i < n then
    have hi' := USize.lt_iff_toNat_lt.mp h
    have hqi : (q + i).toNat = q.toNat + i.toNat := toNat_add_of_lt_size (by
      have := a.n_lt_size; omega)
    copyDown a q n hqn (i+1) (c.set i (by omega) (a.get (q + i) (by omega))) (by simp; omega)
      (by rw [toNat_succ_of_lt h]; omega)
  else c
termination_by n.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

/-- `c[i] := a[q + i] >> s | a[q + i + 1] << (64 - s)` for `i < n`, where `q + n = a.n` and digits
past the end are `0`, for `0 < s < 32`. -/
@[expose] public def shrLoop (a : BigNat) (q n : USize) (s : UInt64) (hqn : q.toNat + n.toNat = a.n) (i : USize) (c : BigNat)
    (hc : n.toNat ≤ c.n) (_hi : i.toNat ≤ n.toNat) : BigNat :=
  if h : i < n then
    have hi' := USize.lt_iff_toNat_lt.mp h
    have hqi : (q + i).toNat = q.toNat + i.toNat := toNat_add_of_lt_size (by
      have := a.n_lt_size; omega)
    let x := a.get (q + i) (by omega)
    let y := if h2 : i + 1 < n then
        have hqi1 : (q + i + 1).toNat = q.toNat + i.toNat + 1 := by
          rw [toNat_succ_of_lt_size (by have := a.n_lt_size; omega), hqi]
        have := USize.lt_iff_toNat_lt.mp h2
        a.get (q + i + 1) (by rw [toNat_succ_of_lt h] at this; omega)
      else 0
    shrLoop a q n s hqn (i+1) (c.set i (by omega) ((x >>> s) ||| (y <<< (64 - s)))) (by simp; omega)
      (by rw [toNat_succ_of_lt h]; omega)
  else c
termination_by n.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

/-- `a / 2^sh`. -/
@[expose] public def shiftRight (a : BigNat) (sh : USize) : BigNat :=
  let q := sh >>> 6
  let s := (sh &&& 63).toUInt64
  if h : q.toNat < a.n then
    let n := a.usize - q
    have hn : n.toNat = a.n - q.toNat := by
      rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by rw [usize_toNat]; omega)),
        usize_toNat]
    let c := zeros n (by rw [hn]; have := a.n_le; omega)
    have hc : c.n = n.toNat := n_zeros _ _
    (if s == 0 then copyDown a q n (by rw [hn]; omega) 0 c (by omega) (by simp)
     else shrLoop a q n s (by rw [hn]; omega) 0 c (by omega) (by simp)).normalize
  else empty

@[inline, expose] public def getOr0 (a : BigNat) (i : USize) : UInt64 :=
  if h : i < a.usize then a.get i (by rw [← usize_toNat]; exact USize.lt_iff_toNat_lt.mp h) else 0

/-- `c[i] := f a[i] b[i]` for `i < n`, reading digits past the end as `0`. -/
@[specialize, expose] public def zipLoop (f : UInt64 → UInt64 → UInt64) (a b : BigNat) (n i : USize) (c : BigNat)
    (hc : n.toNat ≤ c.n) (_hi : i.toNat ≤ n.toNat) : BigNat :=
  if h : i < n then
    have hi' := USize.lt_iff_toNat_lt.mp h
    zipLoop f a b n (i+1) (c.set i (by omega) (f (getOr0 a i) (getOr0 b i))) (by simp; omega)
      (by rw [toNat_succ_of_lt h]; omega)
  else c
termination_by n.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

@[inline, expose] public def zipWith (f : UInt64 → UInt64 → UInt64) (a b : BigNat) (n : USize)
    (hn : n.toNat ≤ max a.n b.n) : BigNat :=
  zipLoop f a b n 0 (zeros n (by have := a.n_le; have := b.n_le; omega)) (by simp) (by simp)

@[expose] public def land (a b : BigNat) : BigNat :=
  (zipWith (· &&& ·) a b (if a.usize ≤ b.usize then a.usize else b.usize) (by
    split <;> simp only [usize_toNat] <;> omega)).normalize

@[expose] public def lor (a b : BigNat) : BigNat :=
  zipWith (· ||| ·) a b (if a.usize ≤ b.usize then b.usize else a.usize) (by
    split <;> simp only [usize_toNat] <;> omega)

@[expose] public def xor (a b : BigNat) : BigNat :=
  (zipWith (· ^^^ ·) a b (if a.usize ≤ b.usize then b.usize else a.usize) (by
    split <;> simp only [usize_toNat] <;> omega)).normalize

/-! ## Single-digit operations -/

@[expose] public def mulAddSmallLoop (a : BigNat) (la : USize) (hla : la.toNat = a.n) (m : UInt64) (i : USize) (k : UInt64)
    (c : BigNat) (hc : la.toNat < c.n) (_hi : i.toNat ≤ la.toNat) : BigNat :=
  if h : i < la then
    have hi' := USize.lt_iff_toNat_lt.mp h
    let p := mulAdd (a.get i (by omega)) m 0 k
    mulAddSmallLoop a la hla m (i+1) p.2 (c.set i (by omega) p.1) (by simp; omega)
      (by rw [toNat_succ_of_lt h]; omega)
  else c.set la (by omega) k
termination_by la.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

/-- `a * m + k`. -/
@[expose] public def mulAddSmall (a : BigNat) (m k : UInt64) : Res BigNat :=
  if h : (a.n + 1) * 8 ≤ maxBytes then
    pure (mulAddSmallLoop a a.usize a.usize_toNat m 0 k
      (zeros (a.usize + 1) (by rw [a.usize_succ_toNat]; exact h))
      (by rw [n_zeros, a.usize_succ_toNat, a.usize_toNat]; omega) (by simp)).normalize
  else Res.oom ()

@[expose] public def div1Loop (a : BigNat) (d : UInt64) (j : USize) (hj : j.toNat ≤ a.n) (r : UInt64) (q : BigNat)
    (hq : j.toNat ≤ q.n) : BigNat × UInt64 :=
  if h : 0 < j then
    have hj0 : 0 < j.toNat := USize.lt_iff_toNat_lt.mp h
    have hp := toNat_pred hj0
    let p := divStep r (a.get (j - 1) (by omega)) d
    div1Loop a d (j - 1) (by omega) p.2 (q.set (j - 1) (by omega) p.1)
      (by simp; omega)
  else (q, r)
termination_by j.toNat
decreasing_by rw [hp]; omega

/-- Quotient and remainder by a nonzero single digit `d`. -/
@[expose] public def divModSmall (a : BigNat) (d : UInt64) : BigNat × UInt64 :=
  let p := div1Loop a d a.usize a.usize_le 0 (zeros a.usize (by
    rw [a.usize_toNat]; exact a.n_le)) (by rw [n_zeros]; exact Nat.le_refl _)
  (p.1.normalize, p.2)

/--
Digits `i, …` of the exact quotient by an odd `d`, from the low digit up, where `dinv * d = 1`
modulo `2^64` and `b` is the borrow into digit `i`: each quotient digit is `(a[i] - b) * dinv`.
-/
@[expose] public def divExactLoop (a : BigNat) (d dinv : UInt64) (la : USize) (hla : la.toNat = a.n)
    (i : USize) (_hi : i.toNat ≤ la.toNat) (b : UInt64) (q : BigNat) (hq : la.toNat = q.n) : BigNat :=
  if h : i < la then
    have hi' := USize.lt_iff_toNat_lt.mp h
    let x := a.get i (by omega)
    let qi := (x - b) * dinv
    divExactLoop a d dinv la hla (i + 1) (by rw [toNat_succ_of_lt h]; omega)
      (qi.mulHi d + (if x < b then 1 else 0)) (q.set i (by omega) qi) (by simp; omega)
  else q
termination_by la.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

/--
`a / d` for an odd `d` that divides `a`, where `dinv * d = 1` modulo `2^64`: Hensel division, with a
multiplication per digit rather than a division.
-/
@[expose] public def divExact (a : BigNat) (d dinv : UInt64) : BigNat :=
  (divExactLoop a d dinv a.usize a.usize_toNat 0 (by simp) 0 (zeros a.usize (by
    rw [a.usize_toNat]; exact a.n_le)) (by rw [n_zeros])).normalize

@[expose] public def ofUInt64 (x : UInt64) : BigNat :=
  have h1 : (1 : USize).toNat = 1 := by simp
  ((zeros 1 (by rw [h1]; have := eight_le_maxBytes; omega)).set 0 (by simp [h1]) x).normalize

/-- The `BigNat` with the digits `lo, hi`. -/
@[inline, expose] public def ofWords2 (lo hi : UInt64) : BigNat :=
  (((zeros 2 (by rw [two_usize_toNat]; have := twentyfour_le_maxBytes; omega)).set 0
    (by simp [two_usize_toNat]) lo).set 1 (by simp [two_usize_toNat]) hi).normalize

@[simp] public theorem n_copyLoop (a la q i hla c hc hi) : (copyLoop a la q i hla c hc hi).n = c.n := by
  fun_induction copyLoop a la q i hla c hc hi <;> simp_all

@[simp] public theorem n_shlLoop (a la q s i hla prev c hc hi) :
    (shlLoop a la q s i hla prev c hc hi).n = c.n := by
  fun_induction shlLoop a la q s i hla prev c hc hi <;> simp_all

@[simp] public theorem n_shrLoop (a q n s hqn i c hc hi) : (shrLoop a q n s hqn i c hc hi).n = c.n := by
  fun_induction shrLoop a q n s hqn i c hc hi <;> simp_all

/-! ## Bit queries -/

/-- `⌊log₂ a⌋` for `a ≠ 0`, and `0` for `a = 0`. -/
@[expose] public def log2 (a : BigNat) : USize :=
  let n := a.usize
  if h : n = 0 then 0
  else
    have hn : 0 < n.toNat := by
      have : n.toNat ≠ 0 := fun h' => h (USize.toNat_inj.mp (by simpa using h'))
      omega
    ((n - 1) <<< 6) + (a.get (n - 1) (by rw [toNat_pred hn, a.usize_toNat] at *; omega)).log2.toUSize

/-- The number of trailing zero bits of `x`, plus `i`, for `x ≠ 0`. -/
@[expose] public def ctz64 (x : UInt64) (i : USize) (hi : i.toNat ≤ 64) : USize :=
  if h : i < 64 ∧ x &&& 1 = 0 then
    have : i.toNat < 64 := by
      have h1 := USize.lt_iff_toNat_lt.mp h.1
      have e64 : (64 : USize).toNat = 64 := by
        rcases System.Platform.numBits_eq with e | e <;> simp [USize.toNat_ofNat, e]
      omega
    have : 64 < USize.size := by
      rcases System.Platform.numBits_eq with e | e <;> simp [USize.size, e]
    ctz64 (x >>> 1) (i + 1) (by rw [toNat_succ_of_lt_size (by omega)]; omega)
  else i
termination_by 64 - i.toNat
decreasing_by
  rw [toNat_succ_of_lt_size (by omega)]; omega

@[expose] public def trailingZerosLoop (a : BigNat) (i : USize) (_hi : i.toNat ≤ a.n) : USize :=
  if h : i < a.usize then
    have hi' : i.toNat < a.n := by have := USize.lt_iff_toNat_lt.mp h; rw [a.usize_toNat] at this; exact this
    let x := a.get i hi'
    if x == 0 then
      trailingZerosLoop a (i + 1) (by rw [toNat_succ_of_lt_size (by have := a.n_lt_size; omega)]; omega)
    else (i <<< 6) + ctz64 x 0 (by simp)
  else 0
termination_by a.n - i.toNat
decreasing_by rw [toNat_succ_of_lt_size (by have := a.n_lt_size; omega)]; omega

/-- The number of trailing zero bits of `a ≠ 0`, and `0` for `a = 0`. -/
@[expose] public def trailingZeros (a : BigNat) : USize := trailingZerosLoop a 0 (by simp)

/-- The value modulo `2^64`. -/
@[expose] public def low64 (a : BigNat) : UInt64 := getOr0 a 0

/-! ## Size bounds -/

@[simp] public theorem n_addTail (a la i hla k c hc hi) : (addTail a la i hla k c hc hi).n = c.n := by
  fun_induction addTail a la i hla k c hc hi <;> simp_all

@[simp] public theorem n_addLoop (a b la lb i hla hlb hab k c hc hi) :
    (addLoop a b la lb i hla hlb hab k c hc hi).n = c.n := by
  fun_induction addLoop a b la lb i hla hlb hab k c hc hi <;> simp_all

public theorem n_addCore (a b hab h) : (addCore a b hab h).n = a.n + 1 := by
  simp only [addCore, n_addLoop, n_zeros, usize_succ_toNat]

public theorem n_add_le (a b : BigNat) : (add a b).get.n ≤ max a.n b.n + 1 := by
  unfold add
  split
  · split
    · have := n_normalize_le (addCore a b ‹_› ‹_›); rw [n_addCore] at this
      simp only [Res.pure_get]; omega
    · simp [n_outOfMemory]
  · split
    · have := n_normalize_le (addCore b a (by omega) ‹_›); rw [n_addCore] at this
      simp only [Res.pure_get]; omega
    · simp [n_outOfMemory]

public theorem n_subTail' (a la i hla k c hc hi) : (subTail a la i hla k c hc hi).n = c.n := by
  fun_induction subTail a la i hla k c hc hi <;> simp_all

public theorem n_subLoop' (a b la lb i hla hlb hab k c hc hi) :
    (subLoop a b la lb i hla hlb hab k c hc hi).n = c.n := by
  fun_induction subLoop a b la lb i hla hlb hab k c hc hi <;> simp_all [n_subTail']

public theorem n_sub_le (a b : BigNat) : (sub a b).n ≤ a.n := by
  have h0 : (empty : BigNat).n = 0 := by simp [empty, BigNat.n, size_replicate]
  unfold sub
  split
  · omega
  · split
    · have := n_normalize_le (subCore a b ‹_›)
      have e : (subCore a b ‹_›).n = a.n := by
        simp only [subCore, n_subLoop', n_zeros, usize_toNat]
      omega
    · omega

public theorem n_get_add_le (a b : BigNat) {k : Nat} (ha : a.n ≤ k) (hb : b.n ≤ k) :
    (add a b).get.n ≤ k + 1 := by
  have := n_add_le a b; omega

public theorem n_shiftLeft_le (a : BigNat) (sh : USize) :
    (shiftLeft a sh).get.n ≤ a.n + sh.toNat / 64 + 1 := by
  have hq := shiftRight_six_toNat sh
  unfold shiftLeft
  dsimp only
  split
  · next h =>
    rw [Res.pure_get]
    refine Nat.le_trans (n_normalize_le _) ?_
    have := maxBytes_lt
    have h1 : (a.usize + sh >>> 6).toNat = a.n + (sh >>> 6).toNat := by
      rw [toNat_add_of_lt_size (by rw [usize_toNat]; omega), usize_toNat]
    have h2 : (a.usize + sh >>> 6 + 1).toNat = a.n + (sh >>> 6).toNat + 1 := by
      rw [toNat_succ_of_lt_size (by rw [h1]; omega), h1]
    split <;> simp only [n_copyLoop, n_shlLoop, n_zeros, h2, hq] <;> omega
  · simp only [Res.oom, n_outOfMemory]; omega

/-! ## Normalizing shift -/

/-- `c[q + i] := a[i] << s | a[i-1] >> (64 - s)` for `i ≤ la`, as `shlLoop`, but skipping the top
digit `q + la` if it does not fit into `c`. -/
@[expose] public def shlLoopIn (a : BigNat) (la q : USize) (s : UInt64) (i : USize) (hla : la.toNat = a.n)
    (prev : UInt64) (c : BigNat) (hc : q.toNat + la.toNat ≤ c.n) (_hi : i.toNat ≤ la.toNat) : BigNat :=
  if h : i < la then
    have hi' := USize.lt_iff_toNat_lt.mp h
    have hqi : (q + i).toNat = q.toNat + i.toNat := toNat_add_of_lt_size (by
      have := c.n_lt_size; omega)
    let x := a.get i (by omega)
    shlLoopIn a la q s (i+1) hla x (c.set (q + i) (by omega) ((x <<< s) ||| (prev >>> (64 - s))))
      (by simp; omega) (by rw [toNat_succ_of_lt h]; omega)
  else if h' : q.toNat + la.toNat < c.n then
    have hql : (q + la).toNat = q.toNat + la.toNat := toNat_add_of_lt_size (by
      have := c.n_lt_size; omega)
    c.set (q + la) (by omega) (prev >>> (64 - s))
  else c
termination_by la.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

/--
`a * 2^sh` in a buffer of `m` digits, meaningful for `a * 2^sh < 2^(64 m)`: unlike `shiftLeft`, this
does not need a spare digit above the result, so it cannot run out of memory when the result fits.
-/
@[inline, expose] public def shiftLeftIn (a : BigNat) (sh m : USize) : Res BigNat :=
  let q := sh >>> 6
  let s := (sh &&& 63).toUInt64
  if h : a.n + q.toNat ≤ m.toNat ∧ m.toNat * 8 ≤ maxBytes then
    let c := zeros m h.2
    have hc : c.n = m.toNat := by simp only [c, n_zeros]
    pure (if s == 0 then copyLoop a a.usize q 0 (BigNat.usize_toNat a) c
        (by rw [hc, BigNat.usize_toNat]; omega) (by simp)
      else shlLoopIn a a.usize q s 0 (BigNat.usize_toNat a) 0 c
        (by rw [hc, BigNat.usize_toNat]; omega) (by simp)).normalize
  else Res.oom ()

/-- The number of significant bits. -/
@[inline, expose] public def bitLen (a : BigNat) : USize :=
  let n := a.usize
  if h : n = 0 then 0
  else
    have hn : 0 < n.toNat := by
      have : n.toNat ≠ 0 := fun h' => h (USize.toNat_inj.mp (by simpa using h'))
      omega
    ((n - 1) <<< 6) + (a.get (n - 1) (by rw [toNat_pred hn, a.usize_toNat] at *; omega)).log2.toUSize + 1

end Lean.Runtime.Big
