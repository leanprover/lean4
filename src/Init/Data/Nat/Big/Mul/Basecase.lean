/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Ullrich
-/
module

prelude
public import Init.Data.Nat.Big.Kernel
import all Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Wide

/-!
# Big natural numbers: schoolbook multiplication

Schoolbook products of windows, two multiplier digits per pass, and squares, with the products off
the diagonal two rows at a time and the diagonal added in one pass.
-/

set_option compiler.extract_closed false

namespace Lean.Runtime.Big

open BigNat

/-! ## Digit windows

The multiplication works on windows of digits: `a[ao, ao + n)` is the number with the digits
`a[ao + i]`, `i < n`. A product is written into a window `c[co, co + na + nb)` of a buffer `c`, in
place when `c` is not shared; the other digits of `c` are left unchanged.
-/

/-- Rows `j, j + 1, …` of the schoolbook product `a[ao, ao + na) * b[bo, bo + nb)` into `c[co, …)`,
two at a time. -/
@[expose] public def mulRows (a : BigNat) (ao na : USize) (ha : ao.toNat + na.toNat ≤ a.n)
    (b : BigNat) (bo nb : USize) (hb : bo.toNat + nb.toNat ≤ b.n) (c : BigNat) (co : USize)
    (hc : co.toNat + na.toNat + nb.toNat ≤ c.n) (j : USize) (hj : j.toNat ≤ nb.toNat) : BigNat :=
  have hj1 : (j + 1).toNat = j.toNat + 1 :=
    toNat_succ_of_lt_size (by have := b.n_small; omega)
  if h : j + 1 < nb then
    have h' := USize.lt_iff_toNat_lt.mp h
    have e1 : (bo + j).toNat = bo.toNat + j.toNat := b.add_toNat (by omega)
    have e2 : (bo + j + 1).toNat = bo.toNat + j.toNat + 1 := by
      rw [toNat_succ_of_lt_size (by have := b.n_small; omega), e1]
    have e3 : (co + j).toNat = co.toNat + j.toNat := c.add_toNat (by omega)
    have hj2 : (j + 2).toNat = j.toNat + 2 :=
      (toNat_add_of_lt_size (by have := b.n_small; rw [two_usize_toNat]; omega)).trans
        (by rw [two_usize_toNat])
    mulRows a ao na ha b bo nb hb
      (addmul2Loop a ao na ha (b.get (bo + j) (by omega)) (b.get (bo + j + 1) (by omega)) c
        (co + j) (by omega) 0 (by simp) 0 0)
      co (by simp only [n_addmul2Loop]; omega) (j + 2) (by omega)
  else if h2 : j < nb then
    have h' := USize.lt_iff_toNat_lt.mp h2
    have e1 : (bo + j).toNat = bo.toNat + j.toNat := b.add_toNat (by omega)
    have e3 : (co + j).toNat = co.toNat + j.toNat := c.add_toNat (by omega)
    addmul1Loop a ao na ha (b.get (bo + j) (by omega)) c (co + j) (by omega) 0 (by simp) 0
  else c
termination_by nb.toNat - j.toNat
decreasing_by
  have := USize.lt_iff_toNat_lt.mp h
  rw [hj2]; omega

@[simp] public theorem n_mulRows (a ao na ha b bo nb hb c co hc j hj) :
    (mulRows a ao na ha b bo nb hb c co hc j hj).n = c.n := by
  fun_induction mulRows a ao na ha b bo nb hb c co hc j hj <;> simp_all

/-- `c[co, co + na + nb) := a[ao, ao + na) * b[bo, bo + nb)` by schoolbook, for `0 < nb`. -/
@[expose] public def mulBaseInto (a : BigNat) (ao na : USize) (ha : ao.toNat + na.toNat ≤ a.n)
    (b : BigNat) (bo nb : USize) (hb : bo.toNat + nb.toNat ≤ b.n) (hnb : 0 < nb.toNat)
    (c : BigNat) (co : USize) (hc : co.toNat + na.toNat + nb.toNat ≤ c.n) : BigNat :=
  have h1 : (1 : USize).toNat = 1 := by simp
  mulRows a ao na ha b bo nb hb
    (mul1Loop a ao na ha (b.get bo (by omega)) c co (by omega) 0 (by simp) 0)
    co (by simp only [n_mul1Loop]; omega) 1 (by omega)

@[simp] public theorem n_mulBaseInto (a ao na ha b bo nb hb hnb c co hc) :
    (mulBaseInto a ao na ha b bo nb hb hnb c co hc).n = c.n := by
  simp [mulBaseInto]

/-! ## Squaring by schoolbook -/

/--
Rows `i, i + 1, …` of the products of distinct digits of `a[ao, ao + n)`, where row `i` adds
`a[ao + i + 1, ao + n) * a[ao + i]` at `c[co + 2 i + 1, …)`. Rows `i` and `i + 1` are added in one
pass: `a[ao + i] * a[ao + i + 1]` at digit `2 i + 1`, then
`a[ao + i + 2, ao + n) * (a[ao + i] + a[ao + i + 1] * 2^64)` at digit `2 i + 2` by `addmul2Loop`.
-/
@[expose] public def sqrRows (a : BigNat) (ao n : USize) (ha : ao.toNat + n.toNat ≤ a.n)
    (c : BigNat) (co : USize) (hc : co.toNat + 2 * n.toNat ≤ c.n) (i : USize)
    (hi : i.toNat ≤ n.toNat) : BigNat :=
  have hi1 : (i + 1).toNat = i.toNat + 1 :=
    toNat_succ_of_lt_size (by have := a.n_small; omega)
  have hi2 : (i + 2).toNat = i.toNat + 2 :=
    (toNat_add_of_lt_size (by have := a.n_small; rw [two_usize_toNat]; omega)).trans
      (by rw [two_usize_toNat])
  if h : i + 2 < n then
    have h' := USize.lt_iff_toNat_lt.mp h
    have e1 : (ao + i).toNat = ao.toNat + i.toNat := a.add_toNat (by omega)
    have e2 : (ao + i + 1).toNat = ao.toNat + i.toNat + 1 := by
      rw [toNat_succ_of_lt_size (by have := a.n_small; omega), e1]
    have e3 : (ao + i + 2).toNat = ao.toNat + i.toNat + 2 := by
      rw [toNat_add_of_lt_size (by have := a.n_small; rw [e1, two_usize_toNat]; omega), e1,
        two_usize_toNat]
    have e4 : (n - i - 2).toNat = n.toNat - i.toNat - 2 := by
      rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by
          rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega)), two_usize_toNat]
          omega)),
        USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega)), two_usize_toNat]
    have e5a : (co + i).toNat = co.toNat + i.toNat := c.add_toNat (by omega)
    have e5b : (co + i + i).toNat = co.toNat + 2 * i.toNat := by
      rw [c.add_toNat (by rw [e5a]; omega), e5a]; omega
    have e5 : (co + i + i + 1).toNat = co.toNat + 2 * i.toNat + 1 := by
      rw [toNat_succ_of_lt_size (by have := c.n_small; omega), e5b]
    have e6 : (co + i + i + 2).toNat = co.toNat + 2 * i.toNat + 2 := by
      rw [toNat_add_of_lt_size (by have := c.n_small; rw [e5b, two_usize_toNat]; omega), e5b,
        two_usize_toNat]
    -- no `let`s, which `fun_induction` would keep in the cases
    sqrRows a ao n ha
      (addmul2Loop a (ao + i + 2) (n - i - 2) (by omega) (a.get (ao + i) (by omega))
        (a.get (ao + i + 1) (by omega))
        (c.set (co + i + i + 1) (by omega) (mulAdd (a.get (ao + i) (by omega))
          (a.get (ao + i + 1) (by omega)) (c.get (co + i + i + 1) (by omega)) 0).1)
        (co + i + i + 2) (by simp only [n_set]; omega) 0 (by simp)
        (mulAdd (a.get (ao + i) (by omega)) (a.get (ao + i + 1) (by omega))
          (c.get (co + i + i + 1) (by omega)) 0).2 0)
      co (by simp only [n_addmul2Loop, n_set]; omega) (i + 2) (by omega)
  else if h2 : i + 1 < n then
    have h' := USize.lt_iff_toNat_lt.mp h2
    have e1 : (ao + i + 1).toNat = ao.toNat + i.toNat + 1 := by
      rw [USize.add_assoc, a.add_toNat (by omega), hi1]; omega
    have e2 : (ao + i).toNat = ao.toNat + i.toNat := a.add_toNat (by omega)
    have e3 : (n - i - 1).toNat = n.toNat - i.toNat - 1 := by
      have e5 : (n - i).toNat = n.toNat - i.toNat :=
        USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega))
      rw [toNat_pred (by omega), e5]
    have e4a : (co + i).toNat = co.toNat + i.toNat := c.add_toNat (by omega)
    have e4b : (co + i + i).toNat = co.toNat + 2 * i.toNat := by
      rw [c.add_toNat (by rw [e4a]; omega), e4a]; omega
    have e4 : (co + i + i + 1).toNat = co.toNat + 2 * i.toNat + 1 := by
      rw [toNat_succ_of_lt_size (by have := c.n_small; omega), e4b]
    addmul1Loop a (ao + i + 1) (n - i - 1) (by omega) (a.get (ao + i) (by omega)) c
      (co + i + i + 1) (by omega) 0 (by simp) 0
  else c
termination_by n.toNat - i.toNat
decreasing_by have := USize.lt_iff_toNat_lt.mp h; rw [hi2]; omega

@[simp] public theorem n_sqrRows (a ao n ha c co hc i hi) :
    (sqrRows a ao n ha c co hc i hi).n = c.n := by
  fun_induction sqrRows a ao n ha c co hc i hi <;> simp_all

/--
`c[co + 2 i, co + 2 n) := 2 * c[co + 2 i, co + 2 n) + top + Σ_{j ≥ i} a[ao + j]^2 * 2^(128 (j - i)) + k`
modulo `2^(128 (n - i))`: the doubling of the products of distinct digits and the addition of the
squares of the digits.
-/
@[expose] public def sqrDiag (a : BigNat) (ao n : USize) (ha : ao.toNat + n.toNat ≤ a.n)
    (c : BigNat) (co : USize) (hc : co.toNat + 2 * n.toNat ≤ c.n) (i : USize)
    (_hi : i.toNat ≤ n.toNat) (top k : UInt64) : BigNat :=
  if h : i < n then
    have h' := USize.lt_iff_toNat_lt.mp h
    have e1 : (ao + i).toNat = ao.toNat + i.toNat := a.add_toNat (by omega)
    have e2 : (co + i + i).toNat = co.toNat + 2 * i.toNat := by
      rw [c.add_toNat (by rw [c.add_toNat (by omega)]; omega), c.add_toNat (by omega)]; omega
    have e3 : (co + i + i + 1).toNat = co.toNat + 2 * i.toNat + 1 := by
      rw [toNat_succ_of_lt_size (by have := c.n_small; omega), e2]
    let x := a.get (ao + i) (by omega)
    let c0 := c.get (co + i + i) (by omega)
    let c1 := c.get (co + i + i + 1) (by omega)
    let p := addc ((c0 <<< 1) ||| top) (x * x) k
    let q := addc ((c1 <<< 1) ||| (c0 >>> 63)) (x.mulHi x) p.2
    sqrDiag a ao n ha ((c.set (co + i + i) (by omega) p.1).set (co + i + i + 1) (by simp only [n_set]; omega) q.1)
      co (by simp only [n_set]; omega) (i + 1) (by rw [toNat_succ_of_lt h]; omega) (c1 >>> 63) q.2
  else c
termination_by n.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

@[simp] public theorem n_sqrDiag (a ao n ha c co hc i hi top k) :
    (sqrDiag a ao n ha c co hc i hi top k).n = c.n := by
  fun_induction sqrDiag a ao n ha c co hc i hi top k <;> simp_all

/-- `c[co, co + 2 n) := a[ao, ao + n) ^ 2` by schoolbook, for `0 < n`. -/
@[expose] public def sqrBaseInto (a : BigNat) (ao n : USize) (ha : ao.toNat + n.toNat ≤ a.n)
    (hn : 0 < n.toNat) (c : BigNat) (co : USize) (hc : co.toNat + 2 * n.toNat ≤ c.n) : BigNat :=
  have en : (n + n).toNat = 2 * n.toNat := (c.add_toNat (by omega)).trans (by omega)
  have en1 : (n + n - 1).toNat = 2 * n.toNat - 1 := by rw [toNat_pred (by omega), en]
  have e0 : (co + (n + n - 1)).toNat = co.toNat + 2 * n.toNat - 1 := by
    rw [c.add_toNat (by rw [en1]; omega), en1]; omega
  let c1 := (c.set co (by omega) 0).set (co + (n + n - 1)) (by rw [n_set]; omega) 0
  have hc1 : co.toNat + 2 * n.toNat ≤ c1.n := by simp only [c1, n_set]; omega
  let c2 :=
    if h1 : 1 < n then
      have h1' : 1 < n.toNat := by have := USize.lt_iff_toNat_lt.mp h1; simpa using this
      have e1 : (ao + 1).toNat = ao.toNat + 1 :=
        toNat_succ_of_lt_size (by have := a.n_small; omega)
      have e2 : (n - 1).toNat = n.toNat - 1 := toNat_pred hn
      have e3 : (co + 1).toNat = co.toNat + 1 :=
        toNat_succ_of_lt_size (by have := c1.n_small; omega)
      have one : (1 : USize).toNat = 1 := by simp
      sqrRows a ao n ha
        (mul1Loop a (ao + 1) (n - 1) (by omega) (a.get ao (by omega)) c1 (co + 1)
          (by omega) 0 (by simp) 0)
        co (by rw [n_mul1Loop]; omega) 1 (by omega)
    else c1
  have hc2 : co.toNat + 2 * n.toNat ≤ c2.n := by
    simp only [c2]; split
    · rw [n_sqrRows, n_mul1Loop]; omega
    · omega
  sqrDiag a ao n ha c2 co hc2 0 (by simp) 0 0

@[simp] public theorem n_sqrBaseInto (a ao n ha hn c co hc) :
    (sqrBaseInto a ao n ha hn c co hc).n = c.n := by
  simp only [sqrBaseInto]; split <;> simp

end Lean.Runtime.Big
