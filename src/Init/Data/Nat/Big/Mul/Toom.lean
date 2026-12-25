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
# Big natural numbers: Karatsuba and Toom-Cook multiplication

Karatsuba, Toom-3 and Toom-4 multiplication of windows, and the split of unbalanced operands. Each
takes the multiplication `rec : MulRec N` for its smaller products, which `Init.Data.Nat.Big.Mul`
ties to `mulInto`.
-/

set_option compiler.extract_closed false

namespace Lean.Runtime.Big

open BigNat

/-! ## Window addition and subtraction -/

/--
Whether `a[ao, ao + m) < a[ao + m, ao + m + h)`, for `h ≤ m ≤ h + 1`: the comparison of the halves of
a Karatsuba operand.
-/
@[inline, expose] public def ltHalves (a : BigNat) (ao m h : USize)
    (ha : ao.toNat + m.toNat + h.toNat ≤ a.n) (hm : h.toNat ≤ m.toNat ∧ m.toNat ≤ h.toNat + 1) :
    Bool :=
  have e1 : (ao + m).toNat = ao.toNat + m.toNat := a.add_toNat (by omega)
  if hmh : m = h then ltWin a ao a (ao + m) m (by omega) (by rw [e1]; subst hmh; omega)
  else
    have hmh' : m.toNat = h.toNat + 1 := by
      have : m.toNat ≠ h.toNat := fun e => hmh (USize.toNat_inj.mp e)
      omega
    have e2 : (ao + h).toNat = ao.toNat + h.toNat := a.add_toNat (by omega)
    a.get (ao + h) (by omega) = 0 && ltWin a ao a (ao + m) h (by omega) (by omega)

/--
`|a[ao, ao + m) - a[ao + m, ao + m + h)|` as an `m`-digit buffer, where `lt` says whether the first
half is the smaller one.
-/
@[inline, expose] public def absDiffHalves (a : BigNat) (ao m h : USize)
    (ha : ao.toNat + m.toNat + h.toNat ≤ a.n) (hm : h.toNat ≤ m.toNat) (lt : Bool) : BigNat :=
  have e1 : (ao + m).toNat = ao.toNat + m.toNat := a.add_toNat (by omega)
  have hz : m.toNat * 8 ≤ maxBytes := by have := a.n_le; omega
  if lt then
    subWin (copyWin (zeros m hz) 0 a (ao + m) h (by omega) (by simp only [USize.toNat_zero, n_zeros]; omega)) 0 m (by simp)
      a ao m (by omega) (by omega) 0 (by simp) 0
  else
    subWin (copyWin (zeros m hz) 0 a ao m (by omega) (by simp)) 0 m (by simp)
      a (ao + m) h (by omega) hm 0 (by simp) 0

@[simp] public theorem n_absDiffHalves (a ao m h ha hm lt) :
    (absDiffHalves a ao m h ha hm lt).n = m.toNat := by
  unfold absDiffHalves; split <;> simp

/-! ## Toom-3 evaluation and interpolation -/

/-- The values `v1` at `1`, `vm` at `-1` (`-vm` if `neg`) and `v2` at `2` of a polynomial. -/
public structure Toom3Values where
  v1 : BigNat
  vm : BigNat
  neg : Bool
  v2 : BigNat

/-- The values at `1`, `-1` and `2` of `x0 + x1 X + x2 X^2`. -/
@[inline, expose] public def toom3Eval (x0 x1 x2 : BigNat) : Toom3Values :=
  let s := (add x0 x2).get
  let p1 := (add s x1).get
  let neg := cmp s x1 == .lt
  let pm := if neg then sub x1 s else sub s x1
  let t := (add x2 x2).get
  let t := (add t x1).get
  let t := (add t t).get
  let p2 := (add t x0).get
  ⟨p1, pm, neg, p2⟩

public theorem n_toom3Eval (x0 x1 x2 : BigNat) {k : Nat} (h0 : x0.n ≤ k) (h1 : x1.n ≤ k)
    (h2 : x2.n ≤ k) :
    (toom3Eval x0 x1 x2).v1.n ≤ k + 4 ∧ (toom3Eval x0 x1 x2).vm.n ≤ k + 4 ∧
      (toom3Eval x0 x1 x2).v2.n ≤ k + 4 := by
  simp only [toom3Eval]
  have hs := n_get_add_le x0 x2 h0 h2
  have hp1 := n_get_add_le (add x0 x2).get x1 (k := k + 1) hs (by omega)
  have ht1 := n_get_add_le x2 x2 h2 h2
  have ht2 := n_get_add_le (add x2 x2).get x1 (k := k + 1) ht1 (by omega)
  have ht3 := n_get_add_le (add (add x2 x2).get x1).get (add (add x2 x2).get x1).get ht2 ht2
  have hp2 := n_get_add_le (add (add (add x2 x2).get x1).get (add (add x2 x2).get x1).get).get x0
    (k := k + 3) ht3 (by omega)
  refine ⟨by omega, ?_, by omega⟩
  split
  · have := n_sub_le x1 (add x0 x2).get; omega
  · have := n_sub_le (add x0 x2).get x1; omega

/--
The coefficients `c1, c2, c3` of the product `c0 + c1 X + c2 X^2 + c3 X^3 + c4 X^4` from its values
`r0 = c0`, `r1` at `1`, `rm` at `-1` (`-rm` if `neg`), `r2` at `2` and `ri = c4`.
-/
@[inline, expose] public def toom3Interp (r0 r1 rm : BigNat) (neg : Bool) (r2 ri : BigNat) :
    BigNat × BigNat × BigNat :=
  let s := (add r1 rm).get
  let d := sub r1 rm
  let t1 := shiftRight (if neg then d else s) 1
  let t2 := shiftRight (if neg then s else d) 1
  let e2 := sub (sub t1 r0) ri
  let u := shiftRight (sub (sub (sub r2 r0) (shiftLeft ri 4).get) (shiftLeft e2 2).get) 1
  let e3 := divExact (sub u t2) 3 12297829382473034411
  (sub t2 e3, e2, e3)

/-- `c[co, co + len) += s` modulo `2^(64 len)`, adding at most `len` digits of `s`. -/
@[inline, expose] public def addClamp (c : BigNat) (co len : USize) (hc : co.toNat + len.toNat ≤ c.n)
    (s : BigNat) : BigNat :=
  if h : s.usize ≤ len then
    addWin c co len hc s 0 s.usize (by rw [usize_toNat]; simp) (USize.le_iff_toNat_le.mp h) 0
      (by simp) 0
  else
    have := not_le_toNat h
    addWin c co len hc s 0 len (by rw [usize_toNat] at this; simp; omega) (by omega) 0 (by simp) 0

@[simp] public theorem n_addClamp (c co len hc s) : (addClamp c co len hc s).n = c.n := by
  unfold addClamp; split <;> simp

/--
`c[co, co + 2 n) := r0 + c1 X + c2 X^2 + c3 X^3 + ri X^4` for `X = 2^(64 k)`, where `r0` and `ri`
have at most `2 k` and `2 n - 4 k` digits.
-/
@[inline, expose] public def toom3Compose (c : BigNat) (co n k : USize)
    (hc : co.toNat + 2 * n.toNat ≤ c.n) (hk : 4 * k.toNat ≤ 2 * n.toNat) (r0 e1 e2 e3 ri : BigNat)
    (h0 : r0.n ≤ 2 * k.toNat) (hi : ri.n + 4 * k.toNat ≤ 2 * n.toNat) : BigNat :=
  have en : (n + n).toNat = 2 * n.toNat := (c.add_toNat (by omega)).trans (by omega)
  have e2k : (k + k).toNat = 2 * k.toNat := (c.add_toNat (by omega)).trans (by omega)
  have e3k : (k + k + k).toNat = 3 * k.toNat := by rw [c.add_toNat (by rw [e2k]; omega), e2k]; omega
  have e4k : (k + k + k + k).toNat = 4 * k.toNat := by
    rw [c.add_toNat (by rw [e3k]; omega), e3k]; omega
  have l1 : (n + n - k).toNat = 2 * n.toNat - k.toNat := by
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by rw [en]; omega)), en]
  have l2 : (n + n - (k + k)).toNat = 2 * n.toNat - 2 * k.toNat := by
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by rw [en, e2k]; omega)), en, e2k]
  have l3 : (n + n - (k + k + k)).toNat = 2 * n.toNat - 3 * k.toNat := by
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by rw [en, e3k]; omega)), en, e3k]
  have ec1 : (co + k).toNat = co.toNat + k.toNat := c.add_toNat (by omega)
  have ec2 : (co + (k + k)).toNat = co.toNat + 2 * k.toNat := by
    rw [c.add_toNat (by rw [e2k]; omega), e2k]
  have ec3 : (co + (k + k + k)).toNat = co.toNat + 3 * k.toNat := by
    rw [c.add_toNat (by rw [e3k]; omega), e3k]
  have ec4 : (co + (k + k + k + k)).toNat = co.toNat + 4 * k.toNat := by
    rw [c.add_toNat (by rw [e4k]; omega), e4k]
  let c1 := zeroWin c co (n + n) (by rw [en]; omega)
  have h1 : c1.n = c.n := by simp [c1]
  let c2 := copyWin c1 co r0 0 r0.usize (by rw [usize_toNat]; simp) (by rw [usize_toNat]; omega)
  have h2 : c2.n = c.n := by simp [c2, h1]
  let c3 := copyWin c2 (co + (k + k + k + k)) ri 0 ri.usize (by rw [usize_toNat]; simp)
    (by rw [usize_toNat, ec4]; omega)
  have h3 : c3.n = c.n := by simp [c3, h2]
  let c4 := addClamp c3 (co + k) (n + n - k) (by rw [ec1, l1]; omega) e1
  have h4 : c4.n = c.n := by simp [c4, h3]
  let c5 := addClamp c4 (co + (k + k)) (n + n - (k + k)) (by rw [ec2, l2]; omega) e2
  have h5 : c5.n = c.n := by simp [c5, h4]
  addClamp c5 (co + (k + k + k)) (n + n - (k + k + k)) (by rw [ec3, l3]; omega) e3

@[simp] public theorem n_toom3Compose (c co n k hc hk r0 e1 e2 e3 ri h0 hi) :
    (toom3Compose c co n k hc hk r0 e1 e2 e3 ri h0 hi).n = c.n := by
  simp [toom3Compose]

/-! ## Toom-4 evaluation and interpolation -/

/-- `|x - y|` and whether `x < y`. -/
@[inline, expose] public def absSub (x y : BigNat) : BigNat × Bool :=
  if cmp x y == .lt then (sub y x, true) else (sub x y, false)

public theorem n_absSub_le (x y : BigNat) {k : Nat} (hx : x.n ≤ k) (hy : y.n ≤ k) :
    (absSub x y).1.n ≤ k := by
  unfold absSub; split
  · have := n_sub_le y x; simp only; omega
  · have := n_sub_le x y; simp only; omega

/-- `x * 2^s` for a small shift. -/
@[inline, expose] public def shl (x : BigNat) (s : USize) : BigNat := (shiftLeft x s).get

/--
The values `v1` at `1`, `vm1` at `-1`, `v2` at `2`, `vm2` at `-2` and `vh`, `8` times the value at
`1/2`, of a polynomial, the values at negative points as their magnitude and whether they are
negative.
-/
public structure Toom4Values where
  v1 : BigNat
  vm1 : BigNat × Bool
  v2 : BigNat
  vm2 : BigNat × Bool
  vh : BigNat

/-- The values at `1`, `-1`, `2`, `-2` and `8` times the value at `1/2` of `x0 + x1 X + x2 X^2 + x3 X^3`. -/
@[inline, expose] public def toom4Eval (x0 x1 x2 x3 : BigNat) : Toom4Values :=
  let e := (add x0 x2).get
  let o := (add x1 x3).get
  let e2 := (add x0 (shl x2 2)).get
  let o2 := (add (shl x1 1) (shl x3 3)).get
  ⟨(add e o).get, absSub e o, (add e2 o2).get, absSub e2 o2,
    (add (add (shl x0 3) (shl x1 2)).get (add (shl x2 1) x3).get).get⟩

public theorem n_shl_le (x : BigNat) (s : USize) (hs : s.toNat < 64) {k : Nat} (hx : x.n ≤ k) :
    (shl x s).n ≤ k + 1 := by
  have := n_shiftLeft_le x s
  have : s.toNat / 64 = 0 := Nat.div_eq_of_lt hs
  simp only [shl]; omega

public theorem n_toom4Eval (x0 x1 x2 x3 : BigNat) {k : Nat} (h0 : x0.n ≤ k) (h1 : x1.n ≤ k)
    (h2 : x2.n ≤ k) (h3 : x3.n ≤ k) :
    (toom4Eval x0 x1 x2 x3).v1.n ≤ k + 6 ∧ (toom4Eval x0 x1 x2 x3).vm1.1.n ≤ k + 6 ∧
      (toom4Eval x0 x1 x2 x3).v2.n ≤ k + 6 ∧ (toom4Eval x0 x1 x2 x3).vm2.1.n ≤ k + 6 ∧
      (toom4Eval x0 x1 x2 x3).vh.n ≤ k + 6 := by
  have s0 := n_shl_le x0 3 (Nat.lt_of_le_of_lt (Nat.le_of_eq (usize_lit_toNat _ (by decide))) (by decide)) h0
  have s1 := n_shl_le x1 1 (Nat.lt_of_le_of_lt (Nat.le_of_eq (usize_lit_toNat _ (by decide))) (by decide)) h1
  have s1' := n_shl_le x1 2 (Nat.lt_of_le_of_lt (Nat.le_of_eq (usize_lit_toNat _ (by decide))) (by decide)) h1
  have s2 := n_shl_le x2 2 (Nat.lt_of_le_of_lt (Nat.le_of_eq (usize_lit_toNat _ (by decide))) (by decide)) h2
  have s2' := n_shl_le x2 1 (Nat.lt_of_le_of_lt (Nat.le_of_eq (usize_lit_toNat _ (by decide))) (by decide)) h2
  have s3 := n_shl_le x3 3 (Nat.lt_of_le_of_lt (Nat.le_of_eq (usize_lit_toNat _ (by decide))) (by decide)) h3
  have he := n_get_add_le x0 x2 h0 h2
  have ho := n_get_add_le x1 x3 h1 h3
  have he2 := n_get_add_le x0 (shl x2 2) (k := k + 1) (by omega) s2
  have ho2 := n_get_add_le (shl x1 1) (shl x3 3) s1 s3
  have hp1 := n_get_add_le (add x0 x2).get (add x1 x3).get he ho
  have hp2 := n_get_add_le (add x0 (shl x2 2)).get (add (shl x1 1) (shl x3 3)).get he2 ho2
  have hm1 := n_absSub_le (add x0 x2).get (add x1 x3).get he ho
  have hm2 := n_absSub_le (add x0 (shl x2 2)).get (add (shl x1 1) (shl x3 3)).get he2 ho2
  have hh1 := n_get_add_le (shl x0 3) (shl x1 2) s0 s1'
  have hh2 := n_get_add_le (shl x2 1) x3 (k := k + 1) s2' (by omega)
  have hh := n_get_add_le (add (shl x0 3) (shl x1 2)).get (add (shl x2 1) x3).get hh1 hh2
  simp only [toom4Eval]
  omega

/-- The coefficients `c1, …, c5` of a product `c0 + c1 X + … + c6 X^6`. -/
public structure Toom4Coeffs where
  c1 : BigNat
  c2 : BigNat
  c3 : BigNat
  c4 : BigNat
  c5 : BigNat

/--
The coefficients `c1, …, c5` of `c0 + c1 X + … + c6 X^6` from its values `r0 = c0`, `r1` at `1`, `rm1`
at `-1` (`-rm1` if `neg1`), `r2` at `2`, `rm2` at `-2` (`-rm2` if `neg2`), `rh = 64 P(1/2)` and
`ri = c6`.
-/
@[inline, expose] public def toom4Interp (r0 r1 rm1 : BigNat) (neg1 : Bool) (r2 rm2 : BigNat)
    (neg2 : Bool) (rh ri : BigNat) : Toom4Coeffs :=
  let s1 := (add r1 rm1).get
  let d1 := sub r1 rm1
  let s2 := (add r2 rm2).get
  let d2 := sub r2 rm2
  let ev1 := if neg1 then d1 else s1
  let od1 := if neg1 then s1 else d1
  let ev2 := if neg2 then d2 else s2
  let od2 := if neg2 then s2 else d2
  let e1 := sub (sub (shiftRight ev1 1) r0) ri
  let e2 := sub (sub (shiftRight ev2 1) r0) (shl ri 6)
  let c4 := divExact (shiftRight (sub e2 (shl e1 2)) 2) 3 12297829382473034411
  let c2 := sub e1 c4
  let o1 := shiftRight od1 1
  let o2 := shiftRight od2 2
  let hh := shiftRight (sub (sub (sub (sub rh (shl r0 6)) (shl c2 4)) (shl c4 2)) ri) 1
  let u := divExact (sub o2 o1) 3 12297829382473034411
  let v := sub (shl o1 4) hh
  let c5 := divExact (sub (add (shl u 3) (shl u 2)).get v) 45 5738987045154082725
  let c3 := sub u (add (shl c5 2) c5).get
  ⟨sub (sub o1 c3) c5, c2, c3, c4, c5⟩

/--
`c[co, co + 2 n) := r0 + c1 X + … + c5 X^5 + ri X^6` for `X = 2^(64 k)`, where `r0` and `ri` have at
most `2 k` and `2 n - 6 k` digits.
-/
@[inline, expose] public def toom4Compose (c : BigNat) (co n k : USize)
    (hc : co.toNat + 2 * n.toNat ≤ c.n) (hk : 6 * k.toNat ≤ 2 * n.toNat)
    (r0 e1 e2 e3 e4 e5 ri : BigNat) (h0 : r0.n ≤ 2 * k.toNat)
    (hi : ri.n + 6 * k.toNat ≤ 2 * n.toNat) : BigNat :=
  have en : (n + n).toNat = 2 * n.toNat := (c.add_toNat (by omega)).trans (by omega)
  have ek1 : (k * 1).toNat = 1 * k.toNat := by
    have e : (1 : USize).toNat = 1 := usize_lit_toNat 1 (by decide)
    rw [USize.toNat_mul, e, Nat.mod_eq_of_lt (by
      have := c.n_small; omega), Nat.mul_comm]
  have ec1 : (co + k * 1).toNat = co.toNat + 1 * k.toNat := by
    rw [c.add_toNat (by rw [ek1]; omega), ek1]
  have el1 : (n + n - k * 1).toNat = 2 * n.toNat - 1 * k.toNat := by
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by rw [en, ek1]; omega)), en, ek1]
  have ek2 : (k * 2).toNat = 2 * k.toNat := by
    have e : (2 : USize).toNat = 2 := usize_lit_toNat 2 (by decide)
    rw [USize.toNat_mul, e, Nat.mod_eq_of_lt (by
      have := c.n_small; omega), Nat.mul_comm]
  have ec2 : (co + k * 2).toNat = co.toNat + 2 * k.toNat := by
    rw [c.add_toNat (by rw [ek2]; omega), ek2]
  have el2 : (n + n - k * 2).toNat = 2 * n.toNat - 2 * k.toNat := by
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by rw [en, ek2]; omega)), en, ek2]
  have ek3 : (k * 3).toNat = 3 * k.toNat := by
    have e : (3 : USize).toNat = 3 := usize_lit_toNat 3 (by decide)
    rw [USize.toNat_mul, e, Nat.mod_eq_of_lt (by
      have := c.n_small; omega), Nat.mul_comm]
  have ec3 : (co + k * 3).toNat = co.toNat + 3 * k.toNat := by
    rw [c.add_toNat (by rw [ek3]; omega), ek3]
  have el3 : (n + n - k * 3).toNat = 2 * n.toNat - 3 * k.toNat := by
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by rw [en, ek3]; omega)), en, ek3]
  have ek4 : (k * 4).toNat = 4 * k.toNat := by
    have e : (4 : USize).toNat = 4 := usize_lit_toNat 4 (by decide)
    rw [USize.toNat_mul, e, Nat.mod_eq_of_lt (by
      have := c.n_small; omega), Nat.mul_comm]
  have ec4 : (co + k * 4).toNat = co.toNat + 4 * k.toNat := by
    rw [c.add_toNat (by rw [ek4]; omega), ek4]
  have el4 : (n + n - k * 4).toNat = 2 * n.toNat - 4 * k.toNat := by
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by rw [en, ek4]; omega)), en, ek4]
  have ek5 : (k * 5).toNat = 5 * k.toNat := by
    have e : (5 : USize).toNat = 5 := usize_lit_toNat 5 (by decide)
    rw [USize.toNat_mul, e, Nat.mod_eq_of_lt (by
      have := c.n_small; omega), Nat.mul_comm]
  have ec5 : (co + k * 5).toNat = co.toNat + 5 * k.toNat := by
    rw [c.add_toNat (by rw [ek5]; omega), ek5]
  have el5 : (n + n - k * 5).toNat = 2 * n.toNat - 5 * k.toNat := by
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by rw [en, ek5]; omega)), en, ek5]
  have ek6 : (k * 6).toNat = 6 * k.toNat := by
    have e : (6 : USize).toNat = 6 := usize_lit_toNat 6 (by decide)
    rw [USize.toNat_mul, e, Nat.mod_eq_of_lt (by
      have := c.n_small; omega), Nat.mul_comm]
  have ec6 : (co + k * 6).toNat = co.toNat + 6 * k.toNat := by
    rw [c.add_toNat (by rw [ek6]; omega), ek6]
  have el6 : (n + n - k * 6).toNat = 2 * n.toNat - 6 * k.toNat := by
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by rw [en, ek6]; omega)), en, ek6]
  let c1 := zeroWin c co (n + n) (by rw [en]; omega)
  have h1 : c1.n = c.n := by simp [c1]
  let c2 := copyWin c1 co r0 0 r0.usize (by rw [usize_toNat]; simp) (by rw [usize_toNat]; omega)
  have h2 : c2.n = c.n := by simp [c2, h1]
  let c3 := copyWin c2 (co + k * 6) ri 0 ri.usize (by rw [usize_toNat]; simp)
    (by rw [usize_toNat, ec6]; omega)
  have h3 : c3.n = c.n := by simp [c3, h2]
  let c4 := addClamp c3 (co + k * 1) (n + n - k * 1) (by rw [ec1, el1]; omega) e1
  have h4 : c4.n = c.n := by simp [c4, h3]
  let c5 := addClamp c4 (co + k * 2) (n + n - k * 2) (by rw [ec2, el2]; omega) e2
  have h5 : c5.n = c.n := by simp [c5, h4]
  let c6 := addClamp c5 (co + k * 3) (n + n - k * 3) (by rw [ec3, el3]; omega) e3
  have h6 : c6.n = c.n := by simp [c6, h5]
  let c7 := addClamp c6 (co + k * 4) (n + n - k * 4) (by rw [ec4, el4]; omega) e4
  have h7 : c7.n = c.n := by simp [c7, h6]
  addClamp c7 (co + k * 5) (n + n - k * 5) (by rw [ec5, el5]; omega) e5

@[simp] public theorem n_toom4Compose (c co n k hc hk r0 e1 e2 e3 e4 e5 ri h0 hi) :
    (toom4Compose c co n k hc hk r0 e1 e2 e3 e4 e5 ri h0 hi).n = c.n := by
  simp [toom4Compose]

/-! ## Karatsuba, Toom-3 and Toom-4 products -/

/-- A zero buffer for the product of `x` and `y`. -/
@[inline, expose] public def prodBuf (x y : BigNat) (h : (x.n + y.n) * 8 ≤ maxBytes) : BigNat :=
  zeros (x.usize + y.usize) (by rw [usize_add_toNat x y h]; exact h)

@[simp] public theorem n_prodBuf (x y h) : (prodBuf x y h).n = x.n + y.n := by
  simp [prodBuf, usize_add_toNat x y h]

/-- The Karatsuba split `n = m + h` with `h = ⌊n / 2⌋`. -/
public theorem kara_split (n : USize) :
    (n >>> 1).toNat = n.toNat / 2 ∧ (n - (n >>> 1)).toNat = n.toNat - n.toNat / 2 := by
  have e := shiftRight_one_toNat n
  exact ⟨e, by rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega)), e]⟩

/-- The Toom-3 split `n = 2 k + l` with `k = ⌈n / 3⌉`. -/
public theorem toom3_split (n : USize) (c : BigNat) (hn : n.toNat ≤ c.n) :
    ((n + 2) / 3).toNat = (n.toNat + 2) / 3 := by
  rw [USize.toNat_div, three_usize_toNat, toNat_add_of_lt_size (by
    have := c.n_small; rw [two_usize_toNat]; omega), two_usize_toNat]

/--
A multiplication into a window, for operands of fewer than `N` digits in total: the recursive calls
of `mulInto`.
-/
public abbrev MulRec (N : Nat) : Type :=
  (x : BigNat) → (xo nx : USize) → xo.toNat + nx.toNat ≤ x.n → (y : BigNat) → (yo ny : USize) →
    yo.toNat + ny.toNat ≤ y.n → (c : BigNat) → (co : USize) →
    co.toNat + nx.toNat + ny.toNat ≤ c.n → nx.toNat + ny.toNat < N → {c' : BigNat // c'.n = c.n}

/-- `rec x y` into a fresh buffer, normalized. -/
@[inline, expose] public def MulRec.full {N : Nat} (rec : MulRec N) (x y : BigNat)
    (h : (x.n + y.n) * 8 ≤ maxBytes) (hN : x.n + y.n < N) : BigNat :=
  (rec x 0 x.usize (by simp [usize_toNat]) y 0 y.usize (by simp [usize_toNat]) (prodBuf x y h) 0
    (by simp [usize_toNat]) (by simp [usize_toNat]; omega)).1.normalize

public theorem MulRec.n_full_le {N : Nat} (rec : MulRec N) (x y h hN) :
    (rec.full x y h hN).n ≤ x.n + y.n := by
  have h1 := n_normalize_le (rec x 0 x.usize (by simp [usize_toNat]) y 0 y.usize
    (by simp [usize_toNat]) (prodBuf x y h) 0 (by simp [usize_toNat]) (by simp [usize_toNat]; omega)).1
  have h2 := (rec x 0 x.usize (by simp [usize_toNat]) y 0 y.usize
    (by simp [usize_toNat]) (prodBuf x y h) 0 (by simp [usize_toNat]) (by simp [usize_toNat]; omega)).2
  have h3 := n_prodBuf x y h
  simp only [MulRec.full]; omega

/--
The recombination step of Karatsuba's method on `c[co, co + 2 n)` with `n = m + h`, which holds
`z0 = a0 b0` in its low `2 m` digits and `z2 = a1 b1` above: adds `z0 + z2 - t` at digit `m` if
`sa = sb`, else `z0 + z2 + t`, where `t = |a0 - a1| |b0 - b1|`.
-/
@[inline, expose] public def karaCombine (c : BigNat) (co m h n : USize) (t : BigNat) (sa sb : Bool)
    (hmh : h.toNat ≤ m.toNat ∧ m.toNat ≤ h.toNat + 1) (hh : 2 ≤ h.toNat)
    (hnm : n.toNat = m.toNat + h.toNat) (hc : co.toNat + 2 * n.toNat ≤ c.n) (ht : t.n = 2 * m.toNat) :
    {c' : BigNat // c'.n = c.n} :=
  have ecm : (co + m).toNat = co.toNat + m.toNat := c.add_toNat (by omega)
  have e2m : (m + m).toNat = 2 * m.toNat := (c.add_toNat (by omega)).trans (by omega)
  have e2m1 : (m + m + 1).toNat = 2 * m.toNat + 1 := by
    rw [toNat_succ_of_lt_size (by have := c.n_small; omega), e2m]
  have ecmm : (co + m + m).toNat = co.toNat + 2 * m.toNat := by
    rw [c.add_toNat (by rw [ecm]; omega), ecm]; omega
  have e2h : (h + h).toNat = 2 * h.toNat := (c.add_toNat (by omega)).trans (by omega)
  have enh : (n + h).toNat = n.toNat + h.toNat := c.add_toNat (by omega)
  have hz1 : (m + m + 1).toNat * 8 ≤ maxBytes := by have := c.n_le; omega
  let w0 := copyWin (zeros (m + m + 1) hz1) 0 c co (m + m) (by omega)
    (by rw [n_zeros, e2m1, e2m, USize.toNat_zero]; omega)
  have hw0 : w0.n = 2 * m.toNat + 1 := by simp only [w0, n_copyWin, n_zeros, e2m1]
  let w1 := addWin w0 0 (m + m + 1) (by rw [hw0, e2m1, USize.toNat_zero]; omega) c (co + m + m) (h + h)
    (by rw [ecmm, e2h]; omega) (by rw [e2h, e2m1]; omega) 0 (by simp) 0
  have hw1 : w1.n = 2 * m.toNat + 1 := by simp only [w1, n_addWin, hw0]
  let w2 :=
    if sa = sb then
      subWin w1 0 (m + m + 1) (by rw [hw1, e2m1, USize.toNat_zero]; omega) t 0 (m + m) (by rw [ht, e2m, USize.toNat_zero]; omega)
        (by rw [e2m, e2m1]; omega) 0 (by simp) 0
    else
      addWin w1 0 (m + m + 1) (by rw [hw1, e2m1, USize.toNat_zero]; omega) t 0 (m + m) (by rw [ht, e2m, USize.toNat_zero]; omega)
        (by rw [e2m, e2m1]; omega) 0 (by simp) 0
  have hw2 : w2.n = 2 * m.toNat + 1 := by simp only [w2]; split <;> simp only [n_addWin, n_subWin, hw1]
  ⟨addWin c (co + m) (n + h) (by rw [ecm, enh]; omega) w2 0 (m + m + 1)
    (by rw [hw2, e2m1, USize.toNat_zero]; omega) (by rw [e2m1, enh]; omega) 0 (by simp) 0, by rw [n_addWin]⟩

/--
Karatsuba multiplication of `a[ao, ao + n)` and `b[bo, bo + n)` into `c[co, co + 2 n)`:
`a * b = z0 + (z0 + z2 - (a0 - a1) (b0 - b1)) X + z2 X^2`.
-/
@[inline, expose] public def karaInto {n : USize} (rec : MulRec (2 * n.toNat)) (a : BigNat) (ao : USize)
    (ha : ao.toNat + n.toNat ≤ a.n) (b : BigNat) (bo : USize) (hb : bo.toNat + n.toNat ≤ b.n)
    (c : BigNat) (co : USize) (hc : co.toNat + 2 * n.toNat ≤ c.n) (hn : 4 ≤ n.toNat) :
    {c' : BigNat // c'.n = c.n} :=
  have hh : {x : USize // x.toNat = n.toNat / 2} := ⟨n >>> 1, (kara_split n).1⟩
  have hm : {x : USize // x.toNat = n.toNat - n.toNat / 2} := ⟨n - (n >>> 1), (kara_split n).2⟩
  let h := hh.1
  let m := hm.1
  have eh : h.toNat = n.toNat / 2 := hh.2
  have em : m.toNat = n.toNat - n.toNat / 2 := hm.2
  have ham : ao.toNat + m.toNat + h.toNat ≤ a.n := by omega
  have hbm : bo.toNat + m.toNat + h.toNat ≤ b.n := by omega
  have hmh : h.toNat ≤ m.toNat ∧ m.toNat ≤ h.toNat + 1 := by omega
  have eam : (ao + m).toNat = ao.toNat + m.toNat := a.add_toNat (by omega)
  have ebm : (bo + m).toNat = bo.toNat + m.toNat := b.add_toNat (by omega)
  have ecm : (co + m).toNat = co.toNat + m.toNat := c.add_toNat (by omega)
  have e2m : (m + m).toNat = 2 * m.toNat := (c.add_toNat (by omega)).trans (by omega)
  have ecmm : (co + m + m).toNat = co.toNat + 2 * m.toNat := by
    rw [c.add_toNat (by rw [ecm]; omega), ecm]; omega
  let sa := ltHalves a ao m h ham hmh
  let sb := ltHalves b bo m h hbm hmh
  let da := absDiffHalves a ao m h ham hmh.1 sa
  let db := absDiffHalves b bo m h hbm hmh.1 sb
  let c1 := rec a ao m (by omega) b bo m (by omega) c co (by omega) (by omega)
  let c2 := rec a (ao + m) h (by omega) b (bo + m) h (by omega) c1.1 (co + m + m)
    (by rw [ecmm, c1.2]; omega) (by omega)
  have hz : (m + m).toNat * 8 ≤ maxBytes := by have := c.n_le; omega
  let t := rec da 0 m (by rw [n_absDiffHalves, USize.toNat_zero]; omega) db 0 m (by rw [n_absDiffHalves, USize.toNat_zero]; omega) (zeros (m + m) hz) 0
    (by rw [n_zeros, e2m, USize.toNat_zero]; omega) (by omega)
  let r := karaCombine c2.1 co m h n t.1 sa sb hmh (by omega) (by omega) (by rw [c2.2, c1.2]; exact hc)
    (by rw [t.2, n_zeros, e2m])
  ⟨r.1, by rw [r.2, c2.2, c1.2]⟩

/-- Toom-3 multiplication of `a[ao, ao + n)` and `b[bo, bo + n)` into `c[co, co + 2 n)`, with the
evaluation points `0, 1, -1, 2, ∞`. -/
@[inline, expose] public def toom3Into {n : USize} (rec : MulRec (2 * n.toNat)) (a : BigNat) (ao : USize)
    (ha : ao.toNat + n.toNat ≤ a.n) (b : BigNat) (bo : USize) (hb : bo.toNat + n.toNat ≤ b.n)
    (c : BigNat) (co : USize) (hc : co.toNat + 2 * n.toNat ≤ c.n) (hn : 16 ≤ n.toNat) :
    {c' : BigNat // c'.n = c.n} :=
  have hk : {x : USize // x.toNat = (n.toNat + 2) / 3} := ⟨(n + 2) / 3, toom3_split n c (by omega)⟩
  let k := hk.1
  have ek : k.toNat = (n.toNat + 2) / 3 := hk.2
  have e2k : (k + k).toNat = 2 * k.toNat := (c.add_toNat (by omega)).trans (by omega)
  have eak : (ao + k).toNat = ao.toNat + k.toNat := a.add_toNat (by omega)
  have eak2 : (ao + (k + k)).toNat = ao.toNat + 2 * k.toNat := by
    rw [a.add_toNat (by rw [e2k]; omega), e2k]
  have ean : (ao + n).toNat = ao.toNat + n.toNat := a.add_toNat (by omega)
  have ebk : (bo + k).toNat = bo.toNat + k.toNat := b.add_toNat (by omega)
  have ebk2 : (bo + (k + k)).toNat = bo.toNat + 2 * k.toNat := by
    rw [b.add_toNat (by rw [e2k]; omega), e2k]
  have ebn : (bo + n).toNat = bo.toNat + n.toNat := b.add_toNat (by omega)
  let a0 := slice a ao (ao + k)
  let a1 := slice a (ao + k) (ao + (k + k))
  let a2 := slice a (ao + (k + k)) (ao + n)
  let b0 := slice b bo (bo + k)
  let b1 := slice b (bo + k) (bo + (k + k))
  let b2 := slice b (bo + (k + k)) (bo + n)
  have sa0 : a0.n ≤ k.toNat := by
    have : a0.n ≤ (ao + k).toNat - ao.toNat := (n_slice_le a ao (ao + k)).1; omega
  have sa1 : a1.n ≤ k.toNat := by
    have : a1.n ≤ (ao + (k + k)).toNat - (ao + k).toNat := (n_slice_le a _ _).1; omega
  have sa2 : a2.n ≤ n.toNat - 2 * k.toNat := by
    have : a2.n ≤ (ao + n).toNat - (ao + (k + k)).toNat := (n_slice_le a _ _).1; omega
  have sb0 : b0.n ≤ k.toNat := by
    have : b0.n ≤ (bo + k).toNat - bo.toNat := (n_slice_le b bo (bo + k)).1; omega
  have sb1 : b1.n ≤ k.toNat := by
    have : b1.n ≤ (bo + (k + k)).toNat - (bo + k).toNat := (n_slice_le b _ _).1; omega
  have sb2 : b2.n ≤ n.toNat - 2 * k.toNat := by
    have : b2.n ≤ (bo + n).toNat - (bo + (k + k)).toNat := (n_slice_le b _ _).1; omega
  let pa := toom3Eval a0 a1 a2
  let pb := toom3Eval b0 b1 b2
  have hpa : pa.v1.n ≤ k.toNat + 4 ∧ pa.vm.n ≤ k.toNat + 4 ∧ pa.v2.n ≤ k.toNat + 4 :=
    n_toom3Eval a0 a1 a2 (k := k.toNat) (by omega) (by omega) (by omega)
  have hpb : pb.v1.n ≤ k.toNat + 4 ∧ pb.vm.n ≤ k.toNat + 4 ∧ pb.v2.n ≤ k.toNat + 4 :=
    n_toom3Eval b0 b1 b2 (k := k.toNat) (by omega) (by omega) (by omega)
  have hcn := c.n_le
  let r0 := rec.full a0 b0 (by omega) (by omega)
  let r1 := rec.full pa.v1 pb.v1 (by omega) (by omega)
  let rm := rec.full pa.vm pb.vm (by omega) (by omega)
  let r2 := rec.full pa.v2 pb.v2 (by omega) (by omega)
  let ri := rec.full a2 b2 (by omega) (by omega)
  have hr0 : r0.n ≤ 2 * k.toNat := by
    have : r0.n ≤ a0.n + b0.n := rec.n_full_le a0 b0 (by omega) (by omega); omega
  have hri : ri.n + 4 * k.toNat ≤ 2 * n.toNat := by
    have : ri.n ≤ a2.n + b2.n := rec.n_full_le a2 b2 (by omega) (by omega); omega
  let e := toom3Interp r0 r1 rm (pa.neg != pb.neg) r2 ri
  ⟨toom3Compose c co n k hc (by omega) r0 e.1 e.2.1 e.2.2 ri hr0 hri, by simp⟩

/-- The Toom-4 split `n = 3 k + l` with `k = ⌈n / 4⌉`. -/
public theorem toom4_split (n : USize) (c : BigNat) (hn : n.toNat ≤ c.n) :
    ((n + 3) / 4).toNat = (n.toNat + 3) / 4 := by
  have e3 : (3 : USize).toNat = 3 := usize_lit_toNat 3 (by decide)
  have e4 : (4 : USize).toNat = 4 := usize_lit_toNat 4 (by decide)
  rw [USize.toNat_div, e4, toNat_add_of_lt_size (by have := c.n_small; rw [e3]; omega), e3]

/-- Toom-4 multiplication of `a[ao, ao + n)` and `b[bo, bo + n)` into `c[co, co + 2 n)`, with the
evaluation points `0, 1, -1, 2, -2, 1/2, ∞`. -/
@[inline, expose] public def toom4Into {n : USize} (rec : MulRec (2 * n.toNat)) (a : BigNat) (ao : USize)
    (ha : ao.toNat + n.toNat ≤ a.n) (b : BigNat) (bo : USize) (hb : bo.toNat + n.toNat ≤ b.n)
    (c : BigNat) (co : USize) (hc : co.toNat + 2 * n.toNat ≤ c.n) (hn : 64 ≤ n.toNat) :
    {c' : BigNat // c'.n = c.n} :=
  have hk : {x : USize // x.toNat = (n.toNat + 3) / 4} := ⟨(n + 3) / 4, toom4_split n c (by omega)⟩
  let k := hk.1
  have ek : k.toNat = (n.toNat + 3) / 4 := hk.2
  have e2k : (k + k).toNat = 2 * k.toNat := (c.add_toNat (by omega)).trans (by omega)
  have e3k : (k + k + k).toNat = 3 * k.toNat := by
    rw [c.add_toNat (by rw [e2k]; omega), e2k]; omega
  have eak : (ao + k).toNat = ao.toNat + k.toNat := a.add_toNat (by omega)
  have eak2 : (ao + (k + k)).toNat = ao.toNat + 2 * k.toNat := by
    rw [a.add_toNat (by rw [e2k]; omega), e2k]
  have eak3 : (ao + (k + k + k)).toNat = ao.toNat + 3 * k.toNat := by
    rw [a.add_toNat (by rw [e3k]; omega), e3k]
  have ean : (ao + n).toNat = ao.toNat + n.toNat := a.add_toNat (by omega)
  have ebk : (bo + k).toNat = bo.toNat + k.toNat := b.add_toNat (by omega)
  have ebk2 : (bo + (k + k)).toNat = bo.toNat + 2 * k.toNat := by
    rw [b.add_toNat (by rw [e2k]; omega), e2k]
  have ebk3 : (bo + (k + k + k)).toNat = bo.toNat + 3 * k.toNat := by
    rw [b.add_toNat (by rw [e3k]; omega), e3k]
  have ebn : (bo + n).toNat = bo.toNat + n.toNat := b.add_toNat (by omega)
  let a0 := slice a ao (ao + k)
  let a1 := slice a (ao + k) (ao + (k + k))
  let a2 := slice a (ao + (k + k)) (ao + (k + k + k))
  let a3 := slice a (ao + (k + k + k)) (ao + n)
  let b0 := slice b bo (bo + k)
  let b1 := slice b (bo + k) (bo + (k + k))
  let b2 := slice b (bo + (k + k)) (bo + (k + k + k))
  let b3 := slice b (bo + (k + k + k)) (bo + n)
  have sa0 : a0.n ≤ k.toNat := by
    have : a0.n ≤ (ao + k).toNat - ao.toNat := (n_slice_le a ao (ao + k)).1; omega
  have sa1 : a1.n ≤ k.toNat := by
    have : a1.n ≤ (ao + (k + k)).toNat - (ao + k).toNat := (n_slice_le a _ _).1; omega
  have sa2 : a2.n ≤ k.toNat := by
    have : a2.n ≤ (ao + (k + k + k)).toNat - (ao + (k + k)).toNat := (n_slice_le a _ _).1; omega
  have sa3 : a3.n ≤ n.toNat - 3 * k.toNat := by
    have : a3.n ≤ (ao + n).toNat - (ao + (k + k + k)).toNat := (n_slice_le a _ _).1; omega
  have sb0 : b0.n ≤ k.toNat := by
    have : b0.n ≤ (bo + k).toNat - bo.toNat := (n_slice_le b bo (bo + k)).1; omega
  have sb1 : b1.n ≤ k.toNat := by
    have : b1.n ≤ (bo + (k + k)).toNat - (bo + k).toNat := (n_slice_le b _ _).1; omega
  have sb2 : b2.n ≤ k.toNat := by
    have : b2.n ≤ (bo + (k + k + k)).toNat - (bo + (k + k)).toNat := (n_slice_le b _ _).1; omega
  have sb3 : b3.n ≤ n.toNat - 3 * k.toNat := by
    have : b3.n ≤ (bo + n).toNat - (bo + (k + k + k)).toNat := (n_slice_le b _ _).1; omega
  let pa := toom4Eval a0 a1 a2 a3
  let pb := toom4Eval b0 b1 b2 b3
  have hpa : pa.v1.n ≤ k.toNat + 6 ∧ pa.vm1.1.n ≤ k.toNat + 6 ∧ pa.v2.n ≤ k.toNat + 6 ∧
      pa.vm2.1.n ≤ k.toNat + 6 ∧ pa.vh.n ≤ k.toNat + 6 :=
    n_toom4Eval a0 a1 a2 a3 (k := k.toNat) (by omega) (by omega) (by omega) (by omega)
  have hpb : pb.v1.n ≤ k.toNat + 6 ∧ pb.vm1.1.n ≤ k.toNat + 6 ∧ pb.v2.n ≤ k.toNat + 6 ∧
      pb.vm2.1.n ≤ k.toNat + 6 ∧ pb.vh.n ≤ k.toNat + 6 :=
    n_toom4Eval b0 b1 b2 b3 (k := k.toNat) (by omega) (by omega) (by omega) (by omega)
  have hcn := c.n_le
  let r0 := rec.full a0 b0 (by omega) (by omega)
  let r1 := rec.full pa.v1 pb.v1 (by omega) (by omega)
  let rm1 := rec.full pa.vm1.1 pb.vm1.1 (by omega) (by omega)
  let r2 := rec.full pa.v2 pb.v2 (by omega) (by omega)
  let rm2 := rec.full pa.vm2.1 pb.vm2.1 (by omega) (by omega)
  let rh := rec.full pa.vh pb.vh (by omega) (by omega)
  let ri := rec.full a3 b3 (by omega) (by omega)
  have hr0 : r0.n ≤ 2 * k.toNat := by
    have : r0.n ≤ a0.n + b0.n := rec.n_full_le a0 b0 (by omega) (by omega); omega
  have hri : ri.n + 6 * k.toNat ≤ 2 * n.toNat := by
    have : ri.n ≤ a3.n + b3.n := rec.n_full_le a3 b3 (by omega) (by omega); omega
  let e := toom4Interp r0 r1 rm1 (pa.vm1.2 != pb.vm1.2) r2 rm2 (pa.vm2.2 != pb.vm2.2) rh ri
  ⟨toom4Compose c co n k hc (by omega) r0 e.c1 e.c2 e.c3 e.c4 e.c5 ri hr0 hri, by simp⟩

/-- `a[ao, ao + na) * b[bo, bo + nb)` into `c[co, co + na + nb)` for `nb < na`: `a[ao, ao + nb) * b`,
then the rest of `a` times `b`. -/
@[inline, expose] public def unbalInto {na nb : USize} (rec : MulRec (na.toNat + nb.toNat)) (a : BigNat) (ao : USize)
    (ha : ao.toNat + na.toNat ≤ a.n) (b : BigNat) (bo : USize) (hb : bo.toNat + nb.toNat ≤ b.n)
    (c : BigNat) (co : USize) (hc : co.toNat + na.toNat + nb.toNat ≤ c.n)
    (hn : 0 < nb.toNat ∧ nb.toNat < na.toNat) : {c' : BigNat // c'.n = c.n} :=
  have eab : (ao + nb).toNat = ao.toNat + nb.toNat := a.add_toNat (by omega)
  have ecb : (co + nb).toNat = co.toNat + nb.toNat := c.add_toNat (by omega)
  have eab' : (na - nb).toNat = na.toNat - nb.toNat :=
    USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega))
  let c1 := rec a ao nb (by omega) b bo nb hb c co (by omega) (by omega)
  let s := copyWin (zeros nb (by have := b.n_le; omega)) 0 c1.1 (co + nb) nb
    (by rw [c1.2, ecb]; omega) (by simp)
  let c2 := rec a (ao + nb) (na - nb) (by omega) b bo nb hb c1.1 (co + nb)
    (by rw [c1.2, ecb, eab']; omega) (by omega)
  ⟨addWin c2.1 (co + nb) na (by rw [c2.2, c1.2, ecb]; omega) s 0 nb (by simp [s]) (by omega) 0
    (by simp) 0, by rw [n_addWin, c2.2, c1.2]⟩

end Lean.Runtime.Big
