/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Ullrich, Kim Morrison
-/
module

prelude
public import Init.Data.Nat.Big.Linear
import all Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Wide

/-!
# Big natural numbers: windows and slices

The multiplication and division algorithms work on windows of digits: `a[ao, ao + n)` is the number
with the digits `a[ao + i]`, `i < n`. The loops here update a window `c[co, co + len)` of a buffer
`c` in place when `c` is not shared and leave the other digits of `c` unchanged: addition and
subtraction of a window with carry propagation, increment and decrement, copy and zeroing,
comparison, multiply-adds by one or two digits, and the multiply-subtract passes of long division.
Digit slices and concatenations allocate a fresh buffer.
-/

set_option compiler.extract_closed false

namespace Lean.Runtime.Big

open BigNat

/-! ## Digit slices -/

/-- Digits `[lo, hi)` of `a` for `lo ≤ hi ≤ a.n`. -/
@[inline, expose] public def extractDigits (a : BigNat) (lo hi : USize) (h1 : lo.toNat ≤ hi.toNat) (h2 : hi.toNat ≤ a.n) :
    BigNat where
  bytes := a.bytes.extract (lo <<< 3).toNat (hi <<< 3).toNat
  size_mod := by
    have := maxBytes_lt; have := a.n_le; have := a.n_mul_eight_le
    rw [ByteArray.size_extract, shiftLeft_toNat lo (by omega), shiftLeft_toNat hi (by omega)]
    omega
  size_le := by
    have := a.size_le
    rw [ByteArray.size_extract]
    omega

@[simp] public theorem n_extractDigits (a : BigNat) (lo hi h1 h2) :
    (extractDigits a lo hi h1 h2).n = hi.toNat - lo.toNat := by
  have := maxBytes_lt; have := a.n_le; have := a.n_mul_eight_le
  have hs : (extractDigits a lo hi h1 h2).bytes.size = min (hi.toNat * 8) a.bytes.size - lo.toNat * 8 := by
    simp only [extractDigits, ByteArray.size_extract, shiftLeft_toNat lo (by omega),
      shiftLeft_toNat hi (by omega)]
  show (extractDigits a lo hi h1 h2).bytes.size / 8 = _
  omega

/-- `min hi a.usize`. -/
@[inline, expose] public def clampHi (a : BigNat) (hi : USize) : {h : USize // h.toNat = min hi.toNat a.n} :=
  if h : hi ≤ a.usize then
    ⟨hi, by have := USize.le_iff_toNat_le.mp h; rw [a.usize_toNat] at this; omega⟩
  else ⟨a.usize, by have := not_le_toNat h; rw [a.usize_toNat] at this ⊢; omega⟩

/-- Digits `[lo, min hi a.n)` of `a`, normalized. -/
@[expose] public def slice (a : BigNat) (lo hi : USize) : BigNat :=
  let hi' := clampHi a hi
  if h : hi'.1 ≤ lo then empty
  else (extractDigits a lo hi'.1 (by have := not_le_toNat h; omega) (by rw [hi'.2]; omega)).normalize

public theorem n_slice_le (a : BigNat) (lo hi : USize) :
    (slice a lo hi).n ≤ hi.toNat - lo.toNat ∧ (slice a lo hi).n ≤ a.n - lo.toNat := by
  have hc := (clampHi a hi).2
  unfold slice
  dsimp only
  split
  · have : (empty : BigNat).n = 0 := rfl
    omega
  · next h =>
    have h1 := n_normalize_le (extractDigits a lo (clampHi a hi).1 (by have := not_le_toNat h; omega)
      (by rw [hc]; omega))
    rw [n_extractDigits] at h1
    omega

/-- `a * 2^(64 k)`; aborts if the result would exceed `maxBytes`. -/
@[inline, expose] public def shiftDigits (a : BigNat) (k : USize) : Res BigNat :=
  if a.usize == 0 then pure a else
  if h : (a.n + k.toNat) * 8 ≤ maxBytes then
    have hk : (a.usize + k).toNat = a.n + k.toNat := by
      rw [toNat_add_of_lt_size (by have := maxBytes_lt; rw [a.usize_toNat]; omega), a.usize_toNat]
    let c := zeros (a.usize + k) (by rw [hk]; exact h)
    pure
      { bytes := a.bytes.copySlice 0 c.bytes (k <<< 3).toNat (a.usize <<< 3).toNat
        size_mod := by
          have := maxBytes_lt
          rw [ByteArray.copySlice_eq_append]
          simp only [ByteArray.size_append, ByteArray.size_extract, c, zeros, ByteArray.shrink,
            size_replicate,
            shiftLeft_toNat k (by omega), shiftLeft_toNat a.usize (by rw [a.usize_toNat]; omega), hk,
            a.usize_toNat, ByteArray.size_data]
          have := a.n_mul_eight_le
          omega
        size_le := by
          have := maxBytes_lt
          rw [ByteArray.copySlice_eq_append]
          simp only [ByteArray.size_append, ByteArray.size_extract, c, zeros, ByteArray.shrink,
            size_replicate,
            shiftLeft_toNat k (by omega), shiftLeft_toNat a.usize (by rw [a.usize_toNat]; omega), hk,
            a.usize_toNat, ByteArray.size_data]
          have := a.n_mul_eight_le
          omega }
  else Res.oom ()

/-! ## Digit windows

The multiplication works on windows of digits: `a[ao, ao + n)` is the number with the digits
`a[ao + i]`, `i < n`. A product is written into a window `c[co, co + na + nb)` of a buffer `c`, in
place when `c` is not shared; the other digits of `c` are left unchanged.
-/

/-- `c[co + i] := a[ao + i] * v + k` for `i < n` (with carries), then `c[co + n] := carry`. -/
@[expose] public def mul1Loop (a : BigNat) (ao n : USize) (ha : ao.toNat + n.toNat ≤ a.n) (v : UInt64)
    (c : BigNat) (co : USize) (hc : co.toNat + n.toNat < c.n) (i : USize) (_hi : i.toNat ≤ n.toNat)
    (k : UInt64) : BigNat :=
  if h : i < n then
    have hi' := USize.lt_iff_toNat_lt.mp h
    have e1 : (ao + i).toNat = ao.toNat + i.toNat := a.add_toNat (by omega)
    have e2 : (co + i).toNat = co.toNat + i.toNat := c.add_toNat (by omega)
    let p := mulAdd (a.get (ao + i) (by omega)) v 0 k
    mul1Loop a ao n ha v (c.set (co + i) (by omega) p.1) co (by simp only [n_set]; omega) (i + 1)
      (by rw [toNat_succ_of_lt h]; omega) p.2
  else
    have e : (co + n).toNat = co.toNat + n.toNat := c.add_toNat' hc
    c.set (co + n) (by omega) k
termination_by n.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

/-- `c[co + i] += a[ao + i] * v + k` for `i < n` (with carries), then `c[co + n] := carry`. -/
@[expose] public def addmul1Loop (a : BigNat) (ao n : USize) (ha : ao.toNat + n.toNat ≤ a.n)
    (v : UInt64) (c : BigNat) (co : USize) (hc : co.toNat + n.toNat < c.n) (i : USize)
    (_hi : i.toNat ≤ n.toNat) (k : UInt64) : BigNat :=
  if h : i < n then
    have hi' := USize.lt_iff_toNat_lt.mp h
    have e1 : (ao + i).toNat = ao.toNat + i.toNat := a.add_toNat (by omega)
    have e2 : (co + i).toNat = co.toNat + i.toNat := c.add_toNat (by omega)
    let p := mulAdd (a.get (ao + i) (by omega)) v (c.get (co + i) (by omega)) k
    addmul1Loop a ao n ha v (c.set (co + i) (by omega) p.1) co (by simp only [n_set]; omega) (i + 1)
      (by rw [toNat_succ_of_lt h]; omega) p.2
  else
    have e : (co + n).toNat = co.toNat + n.toNat := c.add_toNat' hc
    c.set (co + n) (by omega) k
termination_by n.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

/--
`c[co + i, …) += a[ao + i, ao + n) * (v0 + v1 * 2^64) + c0 + c1 * 2^64`, writing the final two digits
to `c[co + n]` and `c[co + n + 1]`: two rows of the schoolbook product in one pass. The carry chains
are written so that the compiler emits add-with-carry (as `mulInner2` on `fast-nat-div-dc`).
-/
@[expose] public def addmul2Loop (a : BigNat) (ao n : USize) (ha : ao.toNat + n.toNat ≤ a.n)
    (v0 v1 : UInt64) (c : BigNat) (co : USize) (hc : co.toNat + n.toNat + 1 < c.n) (i : USize)
    (_hi : i.toNat ≤ n.toNat) (c0 c1 : UInt64) : BigNat :=
  if h : i < n then
    have hi' := USize.lt_iff_toNat_lt.mp h
    have e1 : (ao + i).toNat = ao.toNat + i.toNat := a.add_toNat (by omega)
    have e2 : (co + i).toNat = co.toNat + i.toNat := c.add_toNat (by omega)
    let x := a.get (ao + i) (by omega)
    let z := c.get (co + i) (by omega)
    let lo0 := x * v0
    let lo1 := x * v1
    let d := z + lo0
    let e := x.mulHi v0 + (if d < lo0 then 1 else 0)
    let f := e + lo1
    let d2 := d + c0
    let b : UInt64 := if d2 < d then 1 else 0
    let g := f + c1
    let k := g + b
    addmul2Loop a ao n ha v0 v1 (c.set (co + i) (by omega) d2) co (by simp only [n_set]; omega) (i + 1)
      (by rw [toNat_succ_of_lt h]; omega) k
      (x.mulHi v1 + (if f < lo1 then 1 else 0) + (if g < c1 then 1 else 0) + (if k < b then 1 else 0))
  else
    have e : (co + n).toNat = co.toNat + n.toNat := c.add_toNat' (by omega)
    have e' : (co + n + 1).toNat = co.toNat + n.toNat + 1 := by
      rw [toNat_succ_of_lt_size (by have := c.n_small; omega), e]
    (c.set (co + n) (by omega) c0).set (co + n + 1) (by rw [n_set]; omega) c1
termination_by n.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

@[simp] public theorem n_mul1Loop (a ao n ha v c co hc i hi k) :
    (mul1Loop a ao n ha v c co hc i hi k).n = c.n := by
  fun_induction mul1Loop a ao n ha v c co hc i hi k <;> simp_all

@[simp] public theorem n_addmul1Loop (a ao n ha v c co hc i hi k) :
    (addmul1Loop a ao n ha v c co hc i hi k).n = c.n := by
  fun_induction addmul1Loop a ao n ha v c co hc i hi k <;> simp_all

@[simp] public theorem n_addmul2Loop (a ao n ha v0 v1 c co hc i hi c0 c1) :
    (addmul2Loop a ao n ha v0 v1 c co hc i hi c0 c1).n = c.n := by
  fun_induction addmul2Loop a ao n ha v0 v1 c co hc i hi c0 c1 <;> simp_all

/-! ## Window addition and subtraction -/

/-- `c[co + i, co + len) += k` for a carry `k`, modulo `2^(64 (len - i))`. -/
@[expose] public def incrLoop (c : BigNat) (co len : USize) (hc : co.toNat + len.toNat ≤ c.n)
    (i : USize) (_hi : i.toNat ≤ len.toNat) (k : UInt64) : BigNat :=
  if k = 0 then c else
  if h : i < len then
    have hi' := USize.lt_iff_toNat_lt.mp h
    have e : (co + i).toNat = co.toNat + i.toNat := c.add_toNat (by omega)
    let x := c.get (co + i) (by omega) + k
    incrLoop (c.set (co + i) (by omega) x) co len (by simp only [n_set]; omega) (i + 1)
      (by rw [toNat_succ_of_lt h]; omega) (if x = 0 then 1 else 0)
  else c
termination_by len.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

/-- `c[co + i, co + len) -= k` for a borrow `k`, modulo `2^(64 (len - i))`. -/
@[expose] public def decrLoop (c : BigNat) (co len : USize) (hc : co.toNat + len.toNat ≤ c.n)
    (i : USize) (_hi : i.toNat ≤ len.toNat) (k : UInt64) : BigNat :=
  if k = 0 then c else
  if h : i < len then
    have hi' := USize.lt_iff_toNat_lt.mp h
    have e : (co + i).toNat = co.toNat + i.toNat := c.add_toNat (by omega)
    let x := c.get (co + i) (by omega)
    decrLoop (c.set (co + i) (by omega) (x - k)) co len (by simp only [n_set]; omega) (i + 1)
      (by rw [toNat_succ_of_lt h]; omega) (if x = 0 then 1 else 0)
  else c
termination_by len.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

/-- `c[co, co + len) += s[so, so + n) + k` modulo `2^(64 len)`, for `n ≤ len`. -/
@[expose] public def addWin (c : BigNat) (co len : USize) (hc : co.toNat + len.toNat ≤ c.n)
    (s : BigNat) (so n : USize) (hs : so.toNat + n.toNat ≤ s.n) (hn : n.toNat ≤ len.toNat)
    (i : USize) (_hi : i.toNat ≤ n.toNat) (k : UInt64) : BigNat :=
  if h : i < n then
    have hi' := USize.lt_iff_toNat_lt.mp h
    have e1 : (so + i).toNat = so.toNat + i.toNat := s.add_toNat (by omega)
    have e2 : (co + i).toNat = co.toNat + i.toNat := c.add_toNat (by omega)
    let p := addc (c.get (co + i) (by omega)) (s.get (so + i) (by omega)) k
    addWin (c.set (co + i) (by omega) p.1) co len (by simp only [n_set]; omega) s so n hs hn (i + 1)
      (by rw [toNat_succ_of_lt h]; omega) p.2
  else incrLoop c co len hc i (by omega) k
termination_by n.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

/-- `c[co, co + len) -= s[so, so + n) + k` modulo `2^(64 len)`, for `n ≤ len`. -/
@[expose] public def subWin (c : BigNat) (co len : USize) (hc : co.toNat + len.toNat ≤ c.n)
    (s : BigNat) (so n : USize) (hs : so.toNat + n.toNat ≤ s.n) (hn : n.toNat ≤ len.toNat)
    (i : USize) (_hi : i.toNat ≤ n.toNat) (k : UInt64) : BigNat :=
  if h : i < n then
    have hi' := USize.lt_iff_toNat_lt.mp h
    have e1 : (so + i).toNat = so.toNat + i.toNat := s.add_toNat (by omega)
    have e2 : (co + i).toNat = co.toNat + i.toNat := c.add_toNat (by omega)
    let p := subb (c.get (co + i) (by omega)) (s.get (so + i) (by omega)) k
    subWin (c.set (co + i) (by omega) p.1) co len (by simp only [n_set]; omega) s so n hs hn (i + 1)
      (by rw [toNat_succ_of_lt h]; omega) p.2
  else decrLoop c co len hc i (by omega) k
termination_by n.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

@[simp] public theorem n_incrLoop (c co len hc i hi k) : (incrLoop c co len hc i hi k).n = c.n := by
  fun_induction incrLoop c co len hc i hi k <;> simp_all

@[simp] public theorem n_decrLoop (c co len hc i hi k) : (decrLoop c co len hc i hi k).n = c.n := by
  fun_induction decrLoop c co len hc i hi k <;> simp_all

@[simp] public theorem n_addWin (c co len hc s so n hs hn i hi k) :
    (addWin c co len hc s so n hs hn i hi k).n = c.n := by
  fun_induction addWin c co len hc s so n hs hn i hi k <;> simp_all

@[simp] public theorem n_subWin (c co len hc s so n hs hn i hi k) :
    (subWin c co len hc s so n hs hn i hi k).n = c.n := by
  fun_induction subWin c co len hc s so n hs hn i hi k <;> simp_all

/-- `c[co, co + n) := s[so, so + n)`. -/
@[inline, expose] public def copyWin (c : BigNat) (co : USize) (s : BigNat) (so n : USize)
    (hs : so.toNat + n.toNat ≤ s.n) (hc : co.toNat + n.toNat ≤ c.n) : BigNat where
  bytes := s.bytes.copySlice (so <<< 3).toNat c.bytes (co <<< 3).toNat (n <<< 3).toNat
  size_mod := by
    have := maxBytes_lt; have := s.n_le; have := c.n_le; have := s.n_mul_eight_le
    have := c.n_mul_eight_le; have := c.size_le_n_mul_eight; have := c.size_mod
    rw [ByteArray.copySlice_eq_append]
    simp only [ByteArray.size_append, ByteArray.size_extract, ByteArray.size_data,
      shiftLeft_toNat so (by omega), shiftLeft_toNat co (by omega), shiftLeft_toNat n (by omega)]
    omega
  size_le := by
    have := maxBytes_lt; have := s.n_le; have := c.n_le; have := s.n_mul_eight_le
    have := c.n_mul_eight_le; have := c.size_le
    rw [ByteArray.copySlice_eq_append]
    simp only [ByteArray.size_append, ByteArray.size_extract, ByteArray.size_data,
      shiftLeft_toNat so (by omega), shiftLeft_toNat co (by omega), shiftLeft_toNat n (by omega)]
    omega

public theorem size_copyWin (c : BigNat) (co : USize) (s : BigNat) (so n : USize) (hs hc) :
    (copyWin c co s so n hs hc).bytes.size = c.bytes.size := by
  have := maxBytes_lt; have := s.n_le; have := c.n_le; have := s.n_mul_eight_le
  have := c.n_mul_eight_le
  simp only [copyWin]
  rw [ByteArray.copySlice_eq_append]
  simp only [ByteArray.size_append, ByteArray.size_extract, ByteArray.size_data,
    shiftLeft_toNat so (by omega), shiftLeft_toNat co (by omega), shiftLeft_toNat n (by omega)]
  omega

@[simp] public theorem n_copyWin (c co s so n hs hc) : (copyWin c co s so n hs hc).n = c.n := by
  simp only [BigNat.n, size_copyWin]

/-- `c[co, co + n) := 0`. -/
@[inline, expose] public def zeroWin (c : BigNat) (co n : USize) (hc : co.toNat + n.toNat ≤ c.n) :
    BigNat :=
  copyWin c co (zeros n (by have := c.n_le; omega)) 0 n (by simp) hc

@[simp] public theorem n_zeroWin (c co n hc) : (zeroWin c co n hc).n = c.n := by
  simp [zeroWin]

/-- Whether `x[xo, xo + i) < y[yo, yo + i)`. -/
@[expose] public def ltWin (x : BigNat) (xo : USize) (y : BigNat) (yo i : USize)
    (hx : xo.toNat + i.toNat ≤ x.n) (hy : yo.toNat + i.toNat ≤ y.n) : Bool :=
  if h : 0 < i.toNat then
    have hp := toNat_pred h
    have e1 : (xo + (i - 1)).toNat = xo.toNat + (i.toNat - 1) := by
      rw [x.add_toNat (by omega), hp]
    have e2 : (yo + (i - 1)).toNat = yo.toNat + (i.toNat - 1) := by
      rw [y.add_toNat (by omega), hp]
    let u := x.get (xo + (i - 1)) (by omega)
    let v := y.get (yo + (i - 1)) (by omega)
    if u = v then ltWin x xo y yo (i - 1) (by omega) (by omega) else u < v
  else false
termination_by i.toNat
decreasing_by rw [toNat_pred h]; omega

/-! ## Window comparison -/

/-- Whether `a[ao, ao + i)` and `b[bo, bo + i)` are equal, comparing from the top digit down. -/
@[expose] public def eqWin (a : BigNat) (ao : USize) (b : BigNat) (bo : USize) (n : USize)
    (ha : ao.toNat + n.toNat ≤ a.n) (hb : bo.toNat + n.toNat ≤ b.n) (i : USize)
    (hi : i.toNat ≤ n.toNat) : Bool :=
  if h : 0 < i then
    have h' : 0 < i.toNat := USize.lt_iff_toNat_lt.mp h
    have e : (i - 1).toNat = i.toNat - 1 := toNat_pred h'
    if a.get (ao + (i - 1)) (by rw [a.add_toNat (by omega), e]; omega) !=
        b.get (bo + (i - 1)) (by rw [b.add_toNat (by omega), e]; omega) then false
    else eqWin a ao b bo n ha hb (i - 1) (by omega)
  else true
termination_by i.toNat
decreasing_by rw [e]; omega

/-! ## Window copies -/

/-- `res[o + t] := s[t]` for `t < s.n`, within `res`. -/
@[expose] public def copyInto (res s : BigNat) (o t : USize) : BigNat :=
  if h : t < s.usize ∧ o + t < res.usize then
    have ht : t.toNat < s.n := by rw [← usize_toNat]; exact USize.lt_iff_toNat_lt.mp h.1
    have ho : (o + t).toNat < res.n := by rw [← usize_toNat]; exact USize.lt_iff_toNat_lt.mp h.2
    copyInto (res.set (o + t) ho (s.get t ht)) s o (t + 1)
  else res
termination_by s.n - t.toNat
decreasing_by
  have := USize.lt_iff_toNat_lt.mp h.1
  rw [usize_toNat] at this
  rw [toNat_succ_of_lt_size (by have := s.n_lt_size'; omega)]; omega

@[simp] public theorem n_copyInto (res s o t) : (copyInto res s o t).n = res.n := by
  fun_induction copyInto res s o t <;> simp_all

/-! ## Multiply-subtract and add-back -/

/--
`u[off..off+n] -= q * v[0..n)`, modulo `2^(64 (n + 1))`: subtracts `q * v` from the `n + 1` digits of
`u` at `off`, where `k` is the high digit of the product and the borrows so far.
-/
@[expose] public def submul1Loop (q : UInt64) (v : BigNat) (n : USize) (hn : n.toNat ≤ v.n) (off : USize)
    (i : USize) (k : UInt64) (u : BigNat) (hu : off.toNat + n.toNat < u.n) (_hi : i.toNat ≤ n.toNat) :
    BigNat :=
  have hon : (off + n).toNat = off.toNat + n.toNat :=
    toNat_add_of_lt_size (by have := u.n_lt_size; omega)
  if h : i < n then
    have hi' := USize.lt_iff_toNat_lt.mp h
    have hoi : (off + i).toNat = off.toNat + i.toNat :=
      toNat_add_of_lt_size (by have := u.n_lt_size; omega)
    let p := mulAdd q (v.get i (by omega)) 0 k
    let x := u.get (off + i) (by omega)
    submul1Loop q v n hn off (i+1) (p.2 + (if x < p.1 then 1 else 0))
      (u.set (off + i) (by omega) (x - p.1)) (by simp; omega) (by rw [toNat_succ_of_lt h]; omega)
  else u.set (off + n) (by omega) (u.get (off + n) (by omega) - k)
termination_by n.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

@[simp] public theorem n_submul1Loop (q v n hn off i k u hu hi) :
    (submul1Loop q v n hn off i k u hu hi).n = u.n := by
  fun_induction submul1Loop q v n hn off i k u hu hi <;> simp_all

/-- `u[off..off+len) += v[0..len)` (reading digits of `v` past its end as `0`), dropping the final
carry. -/
@[expose] public def addInPlace (v : BigNat) (len off : USize) (i : USize) (k : UInt64) (u : BigNat)
    (hu : off.toNat + len.toNat ≤ u.n) (_hi : i.toNat ≤ len.toNat) : BigNat :=
  if h : i < len then
    have hi' := USize.lt_iff_toNat_lt.mp h
    have hoi : (off + i).toNat = off.toNat + i.toNat :=
      toNat_add_of_lt_size (by have := u.n_lt_size; omega)
    let p := addc (getOr0 v i) (u.get (off + i) (by omega)) k
    addInPlace v len off (i+1) p.2 (u.set (off + i) (by omega) p.1) (by simp; omega)
      (by rw [toNat_succ_of_lt h]; omega)
  else u
termination_by len.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

@[simp] public theorem n_addInPlace (v len off i k u hu hi) : (addInPlace v len off i k u hu hi).n = u.n := by
  fun_induction addInPlace v len off i k u hu hi <;> simp_all

/--
`u[off..off+n+2) -= (q0 + q1 * 2^64) * v[0..n)`, modulo `2^(64 (n + 2))`: one pass for two quotient
digits, where `c0 + c1 * 2^64` is the part of the product and the borrows still to be subtracted.
-/
@[expose] public def submul2Loop (q0 q1 : UInt64) (v : BigNat) (n : USize) (hn : n.toNat ≤ v.n)
    (off i : USize) (c0 c1 : UInt64) (u : BigNat) (hu : off.toNat + n.toNat + 1 < u.n)
    (_hi : i.toNat ≤ n.toNat) : BigNat :=
  have hon : (off + n).toNat = off.toNat + n.toNat :=
    toNat_add_of_lt_size (by have := u.n_lt_size; omega)
  if h : i < n then
    have hi' := USize.lt_iff_toNat_lt.mp h
    have hoi : (off + i).toNat = off.toNat + i.toNat :=
      toNat_add_of_lt_size (by have := u.n_lt_size; omega)
    let y := v.get i (by omega)
    let z := u.get (off + i) (by omega)
    let lo0 := y * q0
    let lo1 := y * q1
    let d := z - lo0
    let e := y.mulHi q0 + (if z < lo0 then 1 else 0)
    let f := e + lo1
    let b := if d < c0 then 1 else 0
    let g := f + c1
    let k := g + b
    submul2Loop q0 q1 v n hn off (i+1) k
      (y.mulHi q1 + (if f < lo1 then 1 else 0) + (if g < c1 then 1 else 0) + (if k < b then 1 else 0))
      (u.set (off + i) (by omega) (d - c0)) (by simp; omega) (by rw [toNat_succ_of_lt h]; omega)
  else
    have hon1 : (off + n + 1).toNat = off.toNat + n.toNat + 1 := by
      rw [toNat_succ_of_lt_size (by have := u.n_lt_size; omega), hon]
    let t0 := u.get (off + n) (by omega)
    let t1 := u.get (off + n + 1) (by omega)
    (u.set (off + n) (by omega) (t0 - c0)).set (off + n + 1) (by rw [n_set, hon1]; omega)
      (t1 - c1 - (if t0 < c0 then 1 else 0))
termination_by n.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

@[simp] public theorem n_submul2Loop (q0 q1 v n hn off i c0 c1 u hu hi) :
    (submul2Loop q0 q1 v n hn off i c0 c1 u hu hi).n = u.n := by
  fun_induction submul2Loop q0 q1 v n hn off i c0 c1 u hu hi <;> simp_all

/-! ## Digit concatenation -/

/-- Digits `[lo, hi)` of `a`, normalized. -/
@[inline, expose] public def digitsBetween (a : BigNat) (lo hi : Nat) : BigNat :=
  slice a lo.toUSize hi.toUSize

/--
`lo % 2^(64 j) + hi * 2^(64 j)`: the low `j` digits of `lo`, padded with zeros, then the digits of
`hi`, in a new buffer; aborts if the result would exceed `maxBytes`.
-/
@[expose] public def concatDigits (lo : BigNat) (j : Nat) (hi : BigNat) : Res BigNat :=
  if h : (j + hi.n) * 8 ≤ maxBytes then
    have := lo.n_mul_eight_le
    have := hi.n_mul_eight_le
    -- room for one more byte, as in `zeros`
    let c := (ByteArray.replicate ((j + hi.n) * 8 + 1) 0).shrink ((j + hi.n) * 8)
    have hc : c.size = (j + hi.n) * 8 := by rw [size_shrink, size_replicate]; omega
    let c := lo.bytes.copySlice 0 c 0 (min lo.n j * 8)
    have hc : c.size = (j + hi.n) * 8 := by
      simp only [c, ByteArray.copySlice_eq_append, ByteArray.size_append, ByteArray.size_extract,
        ByteArray.size_data, hc]
      omega
    pure (BigNat.normalize
      { bytes := hi.bytes.copySlice 0 c (j * 8) (hi.n * 8)
        size_mod := by
          simp only [ByteArray.copySlice_eq_append, ByteArray.size_append, ByteArray.size_extract,
            ByteArray.size_data, hc]
          omega
        size_le := by
          simp only [ByteArray.copySlice_eq_append, ByteArray.size_append, ByteArray.size_extract,
            ByteArray.size_data, hc]
          omega })
  else Res.oom ()

/--
`hi * 2^(64 l) + lo % 2^(64 l)`: the digits of `hi` above the low `l` digits of `lo`, in one
buffer.
-/
@[inline, expose] public def joinDigits (hi lo : BigNat) (l : USize) : Res BigNat :=
  if hi.usize == 0 then pure (slice lo 0 l)
  else if h : (hi.n + l.toNat) * 8 ≤ maxBytes then
    have hk := hi.usize_add_toNat' l h
    let c := zeros (hi.usize + l) (by rw [hk]; exact h)
    have hl8 : (l <<< 3).toNat = l.toNat * 8 := shiftLeft_toNat l (by have := maxBytes_lt; omega)
    have hh8 : (hi.usize <<< 3).toNat = hi.n * 8 :=
      by rw [shiftLeft_toNat hi.usize (by have := maxBytes_lt; rw [hi.usize_toNat]; omega),
        hi.usize_toNat]
    have hc : c.bytes.size = (hi.n + l.toNat) * 8 := by
      simp only [c, bytes_zeros, size_replicate, hk]
    let b := hi.bytes.copySlice 0 c.bytes (l <<< 3).toNat (hi.usize <<< 3).toNat
    have hb : b.size = (hi.n + l.toNat) * 8 := by
      rw [size_copySlice_le _ _ _ _ (by rw [hc, hl8, hh8]; omega)
        (by rw [hh8]; exact hi.n_mul_eight_le), hc]
    let k := clampHi lo l
    have hk8 : (k.1 <<< 3).toNat = k.1.toNat * 8 :=
      shiftLeft_toNat k.1 (by have := maxBytes_lt; have := k.2; omega)
    pure (BigNat.normalize
      { bytes := lo.bytes.copySlice 0 b 0 (k.1 <<< 3).toNat
        size_mod := by
          rw [size_copySlice_le _ _ _ _ (by rw [hb, hk8]; have := k.2; omega)
            (by rw [hk8]; have := k.2; have := lo.n_mul_eight_le; omega), hb]
          omega
        size_le := by
          rw [size_copySlice_le _ _ _ _ (by rw [hb, hk8]; have := k.2; omega)
            (by rw [hk8]; have := k.2; have := lo.n_mul_eight_le; omega), hb]
          omega })
  else Res.oom ()

end Lean.Runtime.Big
