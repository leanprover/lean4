/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

prelude
public import Init.Data.Nat.Big.Ntt.Transform
public import Init.Data.Nat.Big.Kernel
import all Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Wide

/-!
# Big natural numbers: multiplication by number-theoretic transforms

Products of large `BigNat`s by cyclic convolution modulo three or four primes `p < 2^62` with
`2^32 ∣ p - 1`, recombined by the Chinese remainder theorem.

The operands are cut into `cnt` coefficients of `bits` bits. Modulo each prime, both coefficient
sequences are transformed by a radix-4 Cooley–Tukey transform of length `L = 2^k`, multiplied
pointwise, and transformed back. The transform is the reduction tree of `x^L - 1`: a block of
length `2m` that holds a polynomial modulo `x^(2m) - ζ^2` is split into its residues modulo
`x^m - ζ` and `x^m + ζ`, by the butterfly `(u, v) ↦ (u + ζ v, u - ζ v)`. The twiddle `ζ` of block
`j` at every level is entry `j` of one table `T`, with `T[0] = 1` and `T[j]^2 = (-1)^j T[j/2]`.
The inverse butterfly `(u, v) ↦ (u + v, (u - v) ζ⁻¹)` undoes a butterfly up to a factor `2`,
and the pointwise products absorb the factor `L` and the Montgomery factors.

Residues are kept lazily reduced: below `4p` in the forward transform and below `2p` in the
inverse transform, with Montgomery multiplication (`mont`) by constants below `p`.

For lengths between powers of two there is a truncated transform of length `3 Q` with `Q = 2^(k-2)`:
the residues modulo `x^Q - 1`, `x^Q + 1` and `x^Q - i`, for `i = T[1]` a square root of `-1`, are
computed from the three blocks of the operands (`split3Loop`) and transformed as the first three
quarters of a transform of length `4 Q`; the inverse stops at blocks of length `Q`, and
`crt3Loop` recovers the product from its three residues. The modulus `(x^Q - 1) (x^Q + 1) (x^Q - i)`
is not cyclic, so the product must have fewer than `3 Q` coefficients.

The coefficient size is chosen so that the coefficients of the product are below the product of
the primes, and the length, `2^k` or `3 2^(k-2)`, and the number of primes so that the work
`r L (k + 4)` is least.
-/

set_option compiler.extract_closed false

namespace Lean.Runtime.Big

open BigNat

/-! ## Coefficients -/

/-- Word `w` of `x[xo, xo + nx)`, or `0` past it. -/
@[inline, expose] public def wordAt (x : BigNat) (xo nx : USize) (hx : xo.toNat + nx.toNat ≤ x.n)
    (w : USize) : UInt64 :=
  if h : w < nx then
    x.get (xo + w) (by
      have := USize.lt_iff_toNat_lt.mp h
      rw [toNat_add_of_lt_size (by have := x.n_lt_size'; omega)]; omega)
  else 0

/-- The low `b` bits, for `0 < b ≤ 64`. -/
@[inline, expose] public def lowBits (x b : UInt64) : UInt64 := x &&& ((0 - 1) >>> (64 - b))

/--
The coefficient of `bits ≤ 124` bits at bit `pos` of `x[xo, xo + nx)`, as Montgomery
`c 2^-64` modulo `p`, in `(0, 2p)`.
-/
@[inline, expose] public def coeffAt (p pinv : UInt64) (x : BigNat) (xo nx : USize)
    (hx : xo.toNat + nx.toNat ≤ x.n) (bits : UInt64) (pos : USize) : UInt64 :=
  let w := pos >>> 6
  let sh := (pos &&& 63).toUInt64
  let x0 := wordAt x xo nx hx w
  let x1 := wordAt x xo nx hx (w + 1)
  let lo := (x0 >>> sh) ||| ((x1 <<< 1) <<< (63 - sh))
  if bits ≤ 64 then redc p pinv 0 (lowBits lo bits)
  else
    let x2 := wordAt x xo nx hx (w + 2)
    let mid := (x1 >>> sh) ||| ((x2 <<< 1) <<< (63 - sh))
    redc p pinv (lowBits mid (bits - 64)) lo

/-- Stores coefficient `c` at index `i < 2 half` through the first level of the transform. -/
@[inline, expose] public def splitStep (p c : UInt64) (out : BigNat) (half i : USize)
    (hout : half.toNat + half.toNat ≤ out.n) (hi : i.toNat < half.toNat + half.toNat) : BigNat :=
  if hl : i < half then
    have hl := USize.lt_iff_toNat_lt.mp hl
    have e : (i + half).toNat = i.toNat + half.toNat := out.toNat_add_le (by omega)
    (out.set i (by omega) c).set (i + half) (by simp only [n_set]; omega) c
  else
    have hl := not_lt_toNat hl
    have e : (i - half).toNat = i.toNat - half.toNat :=
      USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr hl)
    let o := out.get (i - half) (by omega)
    (out.set (i - half) (by omega) (o + c)).set i (by simp only [n_set]; omega) (o - c + p + p)

@[simp] public theorem n_splitStep (p c out half i hout hi) :
    (splitStep p c out half i hout hi).n = out.n := by
  simp only [splitStep]; split <;> simp only [n_set]

/--
Coefficients `i ≤ c < cnt` of `x[xo, xo + nx)` into `out` of length `2 half`, through the first
level of the transform: `out[c] = out[c + half] = a_c` for `c < half`, then
`out[c - half] += a_c` and `out[c] := out[c - half] - a_c`.
-/
@[expose] public def splitLoop (p pinv : UInt64) (x : BigNat) (xo nx : USize)
    (hx : xo.toNat + nx.toNat ≤ x.n) (bits : UInt64) (bw : USize) (cnt half : USize) (out : BigNat)
    (hout : half.toNat + half.toNat ≤ out.n) (i pos : USize) : BigNat :=
  if h : i < cnt ∧ i < half + half then
    have e : (half + half).toNat = half.toNat + half.toNat := out.toNat_add_le (by omega)
    have h2 : i.toNat < half.toNat + half.toNat := by rw [← e]; exact USize.lt_iff_toNat_lt.mp h.2
    splitLoop p pinv x xo nx hx bits bw cnt half
      (splitStep p (coeffAt p pinv x xo nx hx bits pos) out half i hout h2)
      (by simp only [n_splitStep]; omega) (i + 1) (pos + bw)
  else out
termination_by cnt.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h.1]; have := USize.lt_iff_toNat_lt.mp h.1; omega

@[simp] public theorem n_splitLoop (p pinv x xo nx hx bits bw cnt half out hout i pos) :
    (splitLoop p pinv x xo nx hx bits bw cnt half out hout i pos).n = out.n := by
  fun_induction splitLoop p pinv x xo nx hx bits bw cnt half out hout i pos <;> simp_all

/-! ## Pointwise products -/

/-- `a[i] := a[i] b[i] K` (Montgomery) for `i < a.n`. -/
@[expose] public def pointMul (p pinv K : UInt64) (a b : BigNat) (hab : a.n ≤ b.n) (i : USize) : BigNat :=
  if hu : i < a.usize then
    have h : i.toNat < a.n := a.toNat_of_lt_usize hu
    let p2 := p + p
    let c := mont p pinv (red p2 (mont p pinv (red p2 (a.get i h)) (red p2 (b.get i (by omega))))) K
    pointMul p pinv K (a.set i h c) b (by simp only [n_set]; omega) (i + 1)
  else a
termination_by a.n - i.toNat
decreasing_by simp only [n_set]; rw [toNat_succ_of_lt_size (by have := a.n_lt_size'; omega)]; omega

@[simp] public theorem n_pointMul (p pinv K a b hab i) : (pointMul p pinv K a b hab i).n = a.n := by
  fun_induction pointMul p pinv K a b hab i <;> simp_all

/-- `a[i] := a[i]^2 K` (Montgomery) for `i < a.n`. -/
@[expose] public def pointSqr (p pinv K : UInt64) (a : BigNat) (i : USize) : BigNat :=
  if hu : i < a.usize then
    have h : i.toNat < a.n := a.toNat_of_lt_usize hu
    let p2 := p + p
    let x := red p2 (a.get i h)
    pointSqr p pinv K (a.set i h (mont p pinv (red p2 (mont p pinv x x)) K)) (i + 1)
  else a
termination_by a.n - i.toNat
decreasing_by simp only [n_set]; rw [toNat_succ_of_lt_size (by have := a.n_lt_size'; omega)]; omega

@[simp] public theorem n_pointSqr (p pinv K a i) : (pointSqr p pinv K a i).n = a.n := by
  fun_induction pointSqr p pinv K a i <;> simp_all

/-! ## The convolution modulo one prime -/

/--
The cyclic convolution of length `L = 2^k` of the coefficients of `x` and `y` (of `y` itself
when `sq`) modulo `p_i`: `L` residues below `2p_i`.
-/
@[inline, expose] public def convPrime (i : Nat) (x : BigNat) (xo nx : USize) (hx : xo.toNat + nx.toNat ≤ x.n)
    (y : BigNat) (yo ny : USize) (hy : yo.toNat + ny.toNat ≤ y.n) (sq : Bool) (bits : UInt64)
    (bw cx cy : USize) (k : Nat) (half : USize) (hL : half.toNat * 16 ≤ maxBytes) (h1 : 0 < half.toNat) :
    BigNat :=
  let p := nttP i
  let pinv := nttPinv i
  let r2 := nttR2 i
  let one := red p (mont p pinv 1 r2)
  let wL := sqrN p pinv (nttW i) (32 - k)
  let wLi := sqrN p pinv (nttWi i) (32 - k)
  have hh : half.toNat * 8 ≤ maxBytes := by omega
  let tw := twTable p pinv one wL k half hh h1
  let twi := twTable p pinv one wLi k half hh h1
  let linv := p - ((p - 1) >>> k.toUInt64)
  let r3 := red p (mont p pinv r2 r2)
  let r4 := red p (mont p pinv r3 r2)
  let r5 := red p (mont p pinv r4 r2)
  let K := red p (mont p pinv r5 linv)
  have e2 : (half + half).toNat = half.toNat + half.toNat :=
    toNat_add_of_lt_size (by have := maxBytes_lt; omega)
  have hz : (half + half).toNat * 8 ≤ maxBytes := by omega
  have hzn : half.toNat + half.toNat ≤ (zeros (half + half) hz).n := by rw [n_zeros, e2]; omega
  let fa := fwdTop p pinv (splitLoop p pinv x xo nx hx bits bw cx half (zeros (half + half) hz)
    hzn 0 0) tw (half >>> 1) (k % 2 == 0)
  let fa :=
    if sq then pointSqr p pinv K fa 0
    else
      let fb := fwdTop p pinv (splitLoop p pinv y yo ny hy bits bw cy half
        (zeros (half + half) hz) hzn 0 0) tw (half >>> 1) (k % 2 == 0)
      pointMul p pinv K fa fb (by simp only [fa, fb, n_fwdTop, n_splitLoop]; omega) 0
  invLevels p pinv fa twi 1 (by simp)

/-! ## Truncated transforms

A product with at most `3 L / 4` coefficients is determined by its residues modulo `x^Q - 1`,
`x^Q + 1` and `x^Q - i` for `Q = L / 4` and `i = ζ 1`, a square root of `-1`: the blocks `0`, `1`
and `2` of length `Q` of the transform of length `L` after two levels. The truncated transform
computes these three residues of each operand directly, then the levels below them, the pointwise
products and the inverse levels up to blocks of length `Q`, and recombines the three residues of
the product. This saves a quarter of the work for products that the transform of length `L`
would only fill to between a half and three quarters.
-/

/--
The coefficients `t`, `Q + t` and `2Q + t` of `bits` bits of `x[xo, xo + nx)`, at the bits `pos`,
`pos + qb` and `pos + 2 qb`, into `out[t]`, `out[Q + t]` and `out[2Q + t]` as their contributions
to the residues modulo `x^Q - 1`, `x^Q + 1` and `x^Q - i` (Montgomery form `iw`), for `t < Q`.
-/
@[expose] public def split3Loop (p pinv iw : UInt64) (x : BigNat) (xo nx : USize)
    (hx : xo.toNat + nx.toNat ≤ x.n) (bits : UInt64) (bw Q qb : USize) (out : BigNat)
    (hout : Q.toNat + Q.toNat + Q.toNat ≤ out.n) (t pos : USize) : BigNat :=
  if h : t < Q then
    have ht := USize.lt_iff_toNat_lt.mp h
    have e1 : (Q + t).toNat = Q.toNat + t.toNat := out.toNat_add_le (by omega)
    have e0 : (Q + Q).toNat = Q.toNat + Q.toNat := out.toNat_add_le (by omega)
    have e2 : (Q + Q + t).toNat = Q.toNat + Q.toNat + t.toNat := by
      rw [out.toNat_add_le (by rw [e0]; omega), e0]
    let p2 := p + p
    let c0 := coeffAt p pinv x xo nx hx bits pos
    let c1 := coeffAt p pinv x xo nx hx bits (pos + qb)
    let c2 := coeffAt p pinv x xo nx hx bits (pos + qb + qb)
    let e := red p2 (c0 + c2)
    let f := red p2 (c0 - c2 + p2)
    let m := mont p pinv c1 iw
    split3Loop p pinv iw x xo nx hx bits bw Q qb
      (((out.set t (by omega) (e + c1)).set (Q + t) (by simp only [n_set]; omega) (e - c1 + p2)).set
        (Q + Q + t) (by simp only [n_set]; omega) (f + m))
      (by simp only [n_set]; omega) (t + 1) (pos + bw)
  else out
termination_by Q.toNat - t.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

@[simp] public theorem n_split3Loop (p pinv iw x xo nx hx bits bw Q qb out hout t pos) :
    (split3Loop p pinv iw x xo nx hx bits bw Q qb out hout t pos).n = out.n := by
  fun_induction split3Loop p pinv iw x xo nx hx bits bw Q qb out hout t pos <;> simp_all

/-- Undoes the levels with blocks of length at most `top`, two at a time, from `m = 1`. -/
@[expose] public def invLevelsTo (p pinv : UInt64) (a tw : BigNat) (top : Nat) (m : USize)
    (hm : 0 < m.toNat) : BigNat :=
  if h4 : m.toNat + m.toNat + m.toNat + m.toNat ≤ a.n ∧ m.toNat + m.toNat + m.toNat + m.toNat ≤ top then
    have e2 : (m + m).toNat = m.toNat + m.toNat := a.toNat_add_le (by omega)
    have e3 : (m + m + m).toNat = m.toNat + m.toNat + m.toNat := by
      rw [a.toNat_add_le (by rw [e2]; omega), e2]
    have e4 : (m + m + m + m).toNat = m.toNat + m.toNat + m.toNat + m.toNat := by
      rw [a.toNat_add_le (by rw [e3]; omega), e3]
    invLevelsTo p pinv (if m = 1 then inv4First p pinv a tw 0 0 (by simp) (by simp)
      else inv4Blocks p pinv a tw m hm (by omega) 0 0 (by simp) (by simp)) tw top
      (m + m + m + m) (by omega)
  else if h2 : m.toNat + m.toNat ≤ a.n ∧ m.toNat + m.toNat ≤ top then
    invBlocks p pinv a tw m hm (by omega) 0 0 (by simp) (by simp)
  else a
termination_by a.n - m.toNat
decreasing_by split <;> simp only [n_inv4First, n_inv4Blocks] <;> omega

@[simp] public theorem n_invLevelsTo (p pinv a tw top m hm) : (invLevelsTo p pinv a tw top m hm).n = a.n := by
  fun_induction invLevelsTo p pinv a tw top m hm <;> (try split) <;> simp_all

/--
The coefficients `t`, `Q + t` and `2Q + t` of a polynomial of degree below `3Q` from a quarter of
its residues modulo `x^Q - 1`, `x^Q + 1` and `x^Q - i` at `a[t]`, `a[Q + t]` and `a[2Q + t]`, for
`t < Q`, reduced below `2p`.
-/
@[expose] public def crt3Loop (p pinv iw : UInt64) (a : BigNat) (Q : USize)
    (ha : Q.toNat + Q.toNat + Q.toNat ≤ a.n) (t : USize) : BigNat :=
  if h : t < Q then
    have ht := USize.lt_iff_toNat_lt.mp h
    have e1 : (Q + t).toNat = Q.toNat + t.toNat := a.toNat_add_le (by omega)
    have e0 : (Q + Q).toNat = Q.toNat + Q.toNat := a.toNat_add_le (by omega)
    have e2 : (Q + Q + t).toNat = Q.toNat + Q.toNat + t.toNat := by
      rw [a.toNat_add_le (by rw [e0]; omega), e0]
    let p2 := p + p
    let r0 := a.get t (by omega)
    let r1 := a.get (Q + t) (by omega)
    let r2 := a.get (Q + Q + t) (by omega)
    let s := red p2 (r0 + r1)
    let d := red p2 (r0 - r1 + p2)
    let id := mont p pinv d iw
    let w := red p2 (r2 + r2)
    let u := red p2 (s + w)
    let v := red p2 (s - w + p2)
    crt3Loop p pinv iw
      (((a.set t (by omega) (red p2 (u - id + p2))).set (Q + t) (by simp only [n_set]; omega)
        (red p2 (d + d))).set (Q + Q + t) (by simp only [n_set]; omega) (red p2 (v + id)))
      Q (by simp only [n_set]; omega) (t + 1)
  else a
termination_by Q.toNat - t.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

@[simp] public theorem n_crt3Loop (p pinv iw a Q ha t) : (crt3Loop p pinv iw a Q ha t).n = a.n := by
  fun_induction crt3Loop p pinv iw a Q ha t <;> simp_all

/--
The convolution of `convPrime` for at most `3 Q` coefficients of the product, `Q = 2^(k-2)`, by the
truncated transform: `3 Q` residues below `2p_i`.
-/
@[inline, expose] public def convPrime3 (i : Nat) (x : BigNat) (xo nx : USize)
    (hx : xo.toNat + nx.toNat ≤ x.n) (y : BigNat) (yo ny : USize) (hy : yo.toNat + ny.toNat ≤ y.n)
    (sq : Bool) (bits : UInt64) (bw : USize) (k : Nat) (half : USize)
    (hL : half.toNat * 16 ≤ maxBytes) (h1 : 1 < half.toNat) : BigNat :=
  let p := nttP i
  let pinv := nttPinv i
  let r2 := nttR2 i
  let one := red p (mont p pinv 1 r2)
  let wL := sqrN p pinv (nttW i) (32 - k)
  let wLi := sqrN p pinv (nttWi i) (32 - k)
  have hh : half.toNat * 8 ≤ maxBytes := by omega
  let tw := twTable p pinv one wL k half hh (by omega)
  let twi := twTable p pinv one wLi k half hh (by omega)
  let iw := if h : (1 : USize).toNat < tw.n then tw.get 1 h else 0
  let linv := p - ((p - 1) >>> k.toUInt64)
  let r3 := red p (mont p pinv r2 r2)
  let r4 := red p (mont p pinv r3 r2)
  let r5 := red p (mont p pinv r4 r2)
  let K := red p (mont p pinv r5 linv)
  let Q := half >>> 1
  have eQ : Q.toNat = half.toNat / 2 := usize_shr_toNat half 1 (by decide)
  have e2 : (Q + Q).toNat = Q.toNat + Q.toNat :=
    toNat_add_of_lt_size (by have := maxBytes_lt; omega)
  have e3 : (Q + Q + Q).toNat = Q.toNat + Q.toNat + Q.toNat := by
    rw [toNat_add_of_lt_size (by have := maxBytes_lt; omega), e2]
  have hz : (Q + Q + Q).toNat * 8 ≤ maxBytes := by omega
  have hzn : Q.toNat + Q.toNat + Q.toNat ≤ (zeros (Q + Q + Q) hz).n := by rw [n_zeros, e3]; omega
  let qb := Q * bw
  let fa := fwdTop p pinv (split3Loop p pinv iw x xo nx hx bits bw Q qb (zeros (Q + Q + Q) hz)
    hzn 0 0) tw (Q >>> 1) (k % 2 == 1)
  let fa :=
    if sq then pointSqr p pinv K fa 0
    else
      let fb := fwdTop p pinv (split3Loop p pinv iw y yo ny hy bits bw Q qb
        (zeros (Q + Q + Q) hz) hzn 0 0) tw (Q >>> 1) (k % 2 == 1)
      pointMul p pinv K fa fb (by simp only [fa, fb, n_fwdTop, n_split3Loop]; omega) 0
  let g := invLevelsTo p pinv fa twi Q.toNat 1 (by simp)
  if h : Q.toNat + Q.toNat + Q.toNat ≤ g.n then crt3Loop p pinv iw g Q h 0 else g

/-! ## Recombination

The residues of coefficient `c` modulo the primes are `res[i L + c]`. Garner's algorithm turns
them in place into the digits `v_i` of the coefficient in the mixed radix `p_0, p_1, …`:
`v_i = (res_i - Σ_{j<i} v_j p_0 ⋯ p_(j-1)) (p_0 ⋯ p_(i-1))⁻¹` modulo `p_i`. The product is then
`Σ_i p_0 ⋯ p_(i-1) V_i` with `V_i = Σ_c v_i[c] 2^(bits c)`, by Horner's rule from the top, modulo
`2^(64 n)`.
-/

/-- `a[o + t] := a[o + t]` reduced below `p`, from below `2p`, for `t < L`. -/
@[expose] public def reduceLoop (p : UInt64) (a : BigNat) (o L : USize) (h : o.toNat + L.toNat ≤ a.n)
    (t : USize) : BigNat :=
  if ht : t < L then
    have ht := USize.lt_iff_toNat_lt.mp ht
    have e : (o + t).toNat = o.toNat + t.toNat := a.toNat_add_le (by omega)
    reduceLoop p (a.set (o + t) (by omega) (red p (red (p + p) (a.get (o + t) (by omega))))) o L
      (by simp only [n_set]; omega) (t + 1)
  else a
termination_by L.toNat - t.toNat
decreasing_by rw [toNat_succ_of_lt ht]; omega

@[simp] public theorem n_reduceLoop (p a o L h t) : (reduceLoop p a o L h t).n = a.n := by
  fun_induction reduceLoop p a o L h t <;> simp_all

/-- `a[d + t] := a[d + t] - a[s + t] M` modulo `p` (Montgomery), reduced, for `t < L`. -/
@[expose] public def garnerSub (p pinv M : UInt64) (a : BigNat) (d s L : USize)
    (hd : d.toNat + L.toNat ≤ a.n) (hs : s.toNat + L.toNat ≤ a.n) (t : USize) : BigNat :=
  if ht : t < L then
    have ht := USize.lt_iff_toNat_lt.mp ht
    have e : (d + t).toNat = d.toNat + t.toNat := a.toNat_add_le (by omega)
    have e' : (s + t).toNat = s.toNat + t.toNat := a.toNat_add_le (by omega)
    let x := a.get (d + t) (by omega)
    let y := red p (mont p pinv (a.get (s + t) (by omega)) M)
    garnerSub p pinv M (a.set (d + t) (by omega) (red p (x + p - y))) d s L
      (by simp only [n_set]; omega) (by simp only [n_set]; omega) (t + 1)
  else a
termination_by L.toNat - t.toNat
decreasing_by rw [toNat_succ_of_lt ht]; omega

@[simp] public theorem n_garnerSub (p pinv M a d s L hd hs t) : (garnerSub p pinv M a d s L hd hs t).n = a.n := by
  fun_induction garnerSub p pinv M a d s L hd hs t <;> simp_all

/-- `a[d + t] := a[d + t] Q` (Montgomery), reduced, for `t < L`. -/
@[expose] public def garnerScale (p pinv Q : UInt64) (a : BigNat) (d L : USize)
    (hd : d.toNat + L.toNat ≤ a.n) (t : USize) : BigNat :=
  if ht : t < L then
    have ht := USize.lt_iff_toNat_lt.mp ht
    have e : (d + t).toNat = d.toNat + t.toNat := a.toNat_add_le (by omega)
    garnerScale p pinv Q (a.set (d + t) (by omega) (red p (mont p pinv (a.get (d + t) (by omega)) Q))) d L
      (by simp only [n_set]; omega) (t + 1)
  else a
termination_by L.toNat - t.toNat
decreasing_by rw [toNat_succ_of_lt ht]; omega

@[simp] public theorem n_garnerScale (p pinv Q a d L hd t) : (garnerScale p pinv Q a d L hd t).n = a.n := by
  fun_induction garnerScale p pinv Q a d L hd t <;> simp_all

/-- The Garner digits modulo `p_i`: subtracts the digits `j ≤ l < i`, then scales. -/
@[expose] public def garnerPrime (a : BigNat) (L : USize) (i j : Nat) : BigNat :=
  if j < i then
    let d := USize.ofNat i * L
    let s := USize.ofNat j * L
    if h : d.toNat + L.toNat ≤ a.n ∧ s.toNat + L.toNat ≤ a.n then
      garnerPrime (garnerSub (nttP i) (nttPinv i) (nttGarnerM i j) a d s L h.1 h.2 0) L i (j + 1)
    else a
  else
    let d := USize.ofNat i * L
    if h : d.toNat + L.toNat ≤ a.n then garnerScale (nttP i) (nttPinv i) (nttGarnerQ i) a d L h 0
    else a
termination_by i - j

@[simp] public theorem n_garnerPrime (a L i j) : (garnerPrime a L i j).n = a.n := by
  fun_induction garnerPrime a L i j <;> simp_all

/-- Reduces the residues modulo `p_i` and turns them into Garner digits. -/
@[inline, expose] public def garnerStep (a : BigNat) (L : USize) (i : Nat) : BigNat :=
  let d := USize.ofNat i * L
  let a := if h : d.toNat + L.toNat ≤ a.n then reduceLoop (nttP i) a d L h 0 else a
  if i = 0 then a else garnerPrime a L i 0

@[simp] public theorem n_garnerStep (a L i) : (garnerStep a L i).n = a.n := by
  simp only [garnerStep]; split <;> split <;> simp

/-- The Garner digits modulo `p_i, …, p_(r-1)`. -/
@[expose] public def garnerAll (a : BigNat) (L : USize) (r i : Nat) : BigNat :=
  if i < r then garnerAll (garnerStep a L i) L r (i + 1) else a
termination_by r - i

@[simp] public theorem n_garnerAll (a L r i) : (garnerAll a L r i).n = a.n := by
  fun_induction garnerAll a L r i <;> simp_all

/-- `xw[j, n) := xw[j, n) p + carry`, modulo `2^(64 (n - j))`. -/
@[expose] public def mulAddW (p : UInt64) (xw : BigNat) (j : USize) (carry : UInt64) : BigNat :=
  if h : j < xw.usize then
    have hj : j.toNat < xw.n := xw.toNat_of_lt_usize h
    let m := mulAdd (xw.get j hj) p carry 0
    mulAddW p (xw.set j hj m.1) (j + 1) m.2
  else xw
termination_by xw.n - j.toNat
decreasing_by
  have := xw.toNat_of_lt_usize h
  simp only [n_set]
  rw [toNat_succ_of_lt_size (by have := xw.n_lt_size'; omega)]; omega

@[simp] public theorem n_mulAddW (p xw j carry) : (mulAddW p xw j carry).n = xw.n := by
  fun_induction mulAddW p xw j carry <;> simp_all

/-- `out[o, n) += carry`, modulo `2^(64 (n - o))`. -/
@[expose] public def carryLoop (out : BigNat) (o : USize) (carry : UInt64) : BigNat :=
  if carry = 0 then out
  else if h : o < out.usize then
    have ho : o.toNat < out.n := out.toNat_of_lt_usize h
    let s := out.get o ho + carry
    carryLoop (out.set o ho s) (o + 1) (if s < carry then 1 else 0)
  else out
termination_by out.n - o.toNat
decreasing_by
  have := out.toNat_of_lt_usize h
  simp only [n_set]
  rw [toNat_succ_of_lt_size (by have := out.n_lt_size'; omega)]; omega

@[simp] public theorem n_carryLoop (out o carry) : (carryLoop out o carry).n = out.n := by
  fun_induction carryLoop out o carry <;> simp_all

/-- `out += lo 2^(64 w) + hi 2^(64 (w + 1))`, modulo `2^(64 n)`. -/
@[inline, expose] public def addTwo (out : BigNat) (w : USize) (lo hi : UInt64) : BigNat :=
  if h : w < out.usize then
    have hw : w.toNat < out.n := out.toNat_of_lt_usize h
    let q := addc (out.get w hw) lo 0
    let out := out.set w hw q.1
    if h1 : w + 1 < out.usize then
      have hw1 : (w + 1).toNat < out.n := out.toNat_of_lt_usize h1
      let q' := addc (out.get (w + 1) hw1) hi q.2
      carryLoop (out.set (w + 1) hw1 q'.1) (w + 1 + 1) q'.2
    else out
  else out

@[simp] public theorem n_addTwo (out w lo hi) : (addTwo out w lo hi).n = out.n := by
  simp only [addTwo]; split <;> (try split) <;> simp

/-- `out += Σ_{i ≤ c < cnt} a[o + c] 2^(pos + bw (c - i))`, modulo `2^(64 n)`, for digits below `2^63`. -/
@[expose] public def packAdd (out a : BigNat) (o cnt bw : USize) (h : o.toNat + cnt.toNat ≤ a.n)
    (c pos : USize) : BigNat :=
  if hc : c < cnt then
    have hc := USize.lt_iff_toNat_lt.mp hc
    have e : (o + c).toNat = o.toNat + c.toNat := a.toNat_add_le (by omega)
    let d := a.get (o + c) (by omega)
    let sh := (pos &&& 63).toUInt64
    packAdd (addTwo out (pos >>> 6) (d <<< sh) ((d >>> 1) >>> (63 - sh))) a o cnt bw h (c + 1)
      (pos + bw)
  else out
termination_by cnt.toNat - c.toNat
decreasing_by rw [toNat_succ_of_lt hc]; omega

@[simp] public theorem n_packAdd (out a o cnt bw h c pos) : (packAdd out a o cnt bw h c pos).n = out.n := by
  fun_induction packAdd out a o cnt bw h c pos <;> simp_all

/-- Horner's rule over the primes `i - 1, …, 0`: `out := out p_l + V_l`. -/
@[expose] public def hornerAll (a : BigNat) (L cnt bw : USize) (out : BigNat) : Nat → BigNat
  | 0 => out
  | i + 1 =>
    let o := USize.ofNat i * L
    let out := mulAddW (nttP i) out 0 0
    hornerAll a L cnt bw (if h : o.toNat + cnt.toNat ≤ a.n then packAdd out a o cnt bw h 0 0 else out) i

@[simp] public theorem n_hornerAll (a L cnt bw out i) : (hornerAll a L cnt bw out i).n = out.n := by
  induction i generalizing out <;> simp only [hornerAll] <;> (try split) <;> simp_all

/-! ## Parameters and the product -/

/-- `⌈log₂ n⌉`. -/
@[inline, expose] public def clog2 (n : Nat) : Nat := if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

/-- The number of coefficients of `bits` bits of `n` words. -/
@[inline, expose] public def nttCount (n bits : Nat) : Nat := (64 * n + bits - 1) / bits

/--
Whether `r` primes, length `2^k` and `bits`-bit coefficients fit a product of `na` and `nb` words.
The length is a shift, which does not allocate while it is small, unlike `2 ^ k`.
-/
@[inline, expose] public def nttFits (na nb r k bits : Nat) : Bool :=
  3 ≤ r && r ≤ nttPrimes && 2 ≤ k && k ≤ 32 && 0 < bits && bits ≤ 124 &&
    nttCount na bits + nttCount nb bits ≤ (1 <<< k) + 1 &&
    2 * bits + clog2 (nttCount nb bits) + 1 ≤ 62 * r

/-- The least number of primes, from `3`, for which `bits`-bit coefficients fit, or `0`. -/
@[inline, expose] public def nttPrimesFor (na nb k bits : Nat) : Nat :=
  if nttFits na nb 3 k bits then 3 else if nttFits na nb 4 k bits then 4 else 0

/--
Whether `r` primes, the truncated transform of length `3 2^(k-2)` and `bits`-bit coefficients fit a
product of `na` and `nb` words.
-/
@[inline, expose] public def ntt3Fits (na nb r k bits : Nat) : Bool :=
  3 ≤ r && r ≤ nttPrimes && 4 ≤ k && k ≤ 32 && 0 < bits && bits ≤ 124 &&
    nttCount na bits + nttCount nb bits ≤ 3 * (1 <<< (k - 2)) + 1 &&
    2 * bits + clog2 (nttCount nb bits) + 1 ≤ 62 * r

/-- The least number of primes, from `3`, for which the truncated transform fits, or `0`. -/
@[inline, expose] public def ntt3PrimesFor (na nb k bits : Nat) : Nat :=
  if ntt3Fits na nb 3 k bits then 3 else if ntt3Fits na nb 4 k bits then 4 else 0

/--
The work `r M (k + 4)` of `r` primes and the transform length `M`: `3 2^(k-2)` if `tr`, else `2^k`.
It is a `UInt64`, at most `4 2^32 36 < 2^40` for `k ≤ 32`, so that no big `Nat` arises on 32-bit
platforms.
-/
@[inline, expose] public def nttWork (r k : Nat) (tr : Bool) : UInt64 :=
  r.toUInt64 * (if tr then 3 <<< (k - 2).toUInt64 else 1 <<< k.toUInt64) * (k + 4).toUInt64

/--
`⌈s / (L - 1)⌉`, the coefficient size of `nttSearch` for `s` bits and length `L`, or `0` if it is
above `124`, so that it is a small `Nat`.
-/
@[inline, expose] public def nttBits (s L : UInt64) : Nat :=
  let b := (s + L - 2) / (L - 1)
  if b ≤ 124 then b.toNat else 0

/--
The search over the lengths `2^k` and `3 2^(k-2)`, for `k ≤ 32` and `2^(k+6) ≤ maxBytes`, for the
least work `r M (k + 4)` of `r` primes and length `M`. The lengths, the bit count `s = 64 (na + nb)`
and the work are `UInt64`s, and `na`, `nb`, `k` and the coefficient sizes small, so that no step
creates a big `Nat`, on 32-bit platforms too.
-/
@[expose] public def nttSearch (na nb : Nat) (s : UInt64) (k : Nat) (best : Nat × Nat × Nat × Bool)
    (cost : UInt64) : Nat × Nat × Nat × Bool :=
  let L : UInt64 := 1 <<< k.toUInt64
  if k ≤ 32 ∧ L * 64 ≤ maxBytes.toUInt64 then
    let bits := nttBits s L
    let r := nttPrimesFor na nb k bits
    let c := nttWork r k false
    let bits3 := nttBits s (3 <<< (k - 2).toUInt64)
    let r3 := ntt3PrimesFor na nb k bits3
    let c3 := nttWork r3 k true
    -- the recursion under the conditions, so that the kernel does not unfold it for symbolic sizes
    if r ≠ 0 ∧ (cost = 0 ∨ c < cost) then
      if 4 ≤ k ∧ r3 ≠ 0 ∧ (c = 0 ∨ c3 < c) then nttSearch na nb s (k + 1) (r3, k, bits3, true) c3
      else nttSearch na nb s (k + 1) (r, k, bits, false) c
    else if 4 ≤ k ∧ r3 ≠ 0 ∧ (cost = 0 ∨ c3 < cost) then
      nttSearch na nb s (k + 1) (r3, k, bits3, true) c3
    else nttSearch na nb s (k + 1) best cost
  else best
termination_by 33 - k

/--
`(r, k, bits, tr)`: the parameters for a product of `na` and `nb` words, by the truncated transform
of length `3 2^(k-2)` if `tr`, else by the transform of length `2^k`; `r = 0` if there are none or
`16 (na + nb) > maxBytes`, which keeps `64 na` and `64 nb` small.
-/
@[inline, expose] public def nttParams (na nb : Nat) : Nat × Nat × Nat × Bool :=
  if (na + nb) * 16 ≤ maxBytes then nttSearch na nb (64 * (na + nb).toUInt64) 2 (0, 0, 0, false) 0
  else (0, 0, 0, false)

/-- The residues modulo `p_i`, …, `p_(r-1)` into `res` at `i L`. -/
@[inline, expose] public def convAll (x : BigNat) (xo nx : USize) (hx : xo.toNat + nx.toNat ≤ x.n)
    (y : BigNat) (yo ny : USize) (hy : yo.toNat + ny.toNat ≤ y.n) (sq : Bool) (bits : UInt64)
    (bw cx cy : USize) (k : Nat) (half : USize) (hL : half.toNat * 16 ≤ maxBytes) (h1 : 0 < half.toNat)
    (r : Nat) (res : BigNat) : Nat → BigNat
  | 0 => res
  | i + 1 =>
    convAll x xo nx hx y yo ny hy sq bits bw cx cy k half hL h1 r
      (copyInto res (convPrime (r - (i + 1)) x xo nx hx y yo ny hy sq bits bw cx cy k half hL h1)
        (USize.ofNat (r - (i + 1)) * (half + half)) 0) i

/-- The residues modulo `p_i`, …, `p_(r-1)` into `res` at `i L3`, by the truncated transform. -/
@[inline, expose] public def convAll3 (x : BigNat) (xo nx : USize) (hx : xo.toNat + nx.toNat ≤ x.n)
    (y : BigNat) (yo ny : USize) (hy : yo.toNat + ny.toNat ≤ y.n) (sq : Bool) (bits : UInt64)
    (bw : USize) (k : Nat) (half : USize) (hL : half.toNat * 16 ≤ maxBytes) (h1 : 1 < half.toNat)
    (r : Nat) (L3 : USize) (res : BigNat) : Nat → BigNat
  | 0 => res
  | i + 1 =>
    convAll3 x xo nx hx y yo ny hy sq bits bw k half hL h1 r L3
      (copyInto res (convPrime3 (r - (i + 1)) x xo nx hx y yo ny hy sq bits bw k half hL h1)
        (USize.ofNat (r - (i + 1)) * L3) 0) i

/-! ### Sizes in machine words

The lengths and buffer sizes of a product are computed with shifts of `UInt64`s rather than with
`2 ^ k` on `Nat`, so that choosing them never computes with big numbers. Each is checked against
`maxBytes` before it is used, which bounds it far below `2^64`.
-/

public theorem toNat_toUSize_of_lt' (x : UInt64) (h : x.toNat < USize.size) :
    x.toUSize.toNat = x.toNat := by
  rw [UInt64.toNat_toUSize, ← USize.size_eq_two_pow, Nat.mod_eq_of_lt h]

public theorem toNat_toUInt64_of_lt (k : Nat) (h : k < 2 ^ 64) : k.toUInt64.toNat = k :=
  UInt64.toNat_ofNat_of_lt' h

/-- `x <<< k` for `x * 2^k < 2^64`. -/
public theorem toNat_shl_of_lt (x : UInt64) (k : Nat) (hk : k < 64) (h : x.toNat * 2 ^ k < 2 ^ 64) :
    (x <<< k.toUInt64).toNat = x.toNat * 2 ^ k := by
  rw [UInt64.toNat_shiftLeft, toNat_toUInt64_of_lt k (Nat.lt_trans hk (by decide)),
    Nat.mod_eq_of_lt (show k < 64 from hk), Nat.shiftLeft_eq, Nat.mod_eq_of_lt h]

public theorem toNat_one_shl (k : Nat) (hk : k ≤ 32) :
    ((1 : UInt64) <<< k.toUInt64).toNat = 2 ^ k := by
  have hp : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hk
  have hlt : (1 : UInt64).toNat * 2 ^ k < 2 ^ 64 := by
    rw [UInt64.toNat_one, Nat.one_mul]; exact Nat.lt_of_le_of_lt hp (by decide)
  rw [toNat_shl_of_lt 1 k (by omega) hlt, UInt64.toNat_one, Nat.one_mul]

/-- `2^k` as a `USize`, for `k ≤ 32` and `2^k < USize.size`. -/
@[inline, expose] public def pow2USize (k : Nat) : USize := ((1 : UInt64) <<< k.toUInt64).toUSize

public theorem pow2USize_toNat (k : Nat) (hk : k ≤ 32) (h : 2 ^ k < USize.size) :
    (pow2USize k).toNat = 2 ^ k := by
  rw [pow2USize, toNat_toUSize_of_lt' _ (by rw [toNat_one_shl k hk]; exact h), toNat_one_shl k hk]

/-- `2^k r` as a `USize`, for `k ≤ 32`, `r ≤ 4` and `2^k r < USize.size`. -/
@[inline, expose] public def pow2MulUSize (k r : Nat) : USize :=
  (((1 : UInt64) <<< k.toUInt64) * r.toUInt64).toUSize

public theorem toNat_one_shl_mul (k r : Nat) (hk : k ≤ 32) (hr : r ≤ 4) :
    (((1 : UInt64) <<< k.toUInt64) * r.toUInt64).toNat = 2 ^ k * r := by
  have hp : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hk
  have : 2 ^ k * r ≤ 2 ^ 32 * 4 := Nat.mul_le_mul hp hr
  rw [UInt64.toNat_mul, toNat_one_shl k hk, toNat_toUInt64_of_lt r (by omega),
    Nat.mod_eq_of_lt (show 2 ^ k * r < 2 ^ 64 by omega)]

public theorem pow2MulUSize_toNat (k r : Nat) (hk : k ≤ 32) (hr : r ≤ 4) (h : 2 ^ k * r < USize.size) :
    (pow2MulUSize k r).toNat = 2 ^ k * r := by
  rw [pow2MulUSize, toNat_toUSize_of_lt' _ (by rw [toNat_one_shl_mul k r hk hr]; exact h),
    toNat_one_shl_mul k r hk hr]

public theorem maxBytes_toUInt64 : maxBytes.toUInt64.toNat = maxBytes :=
  toNat_toUInt64_of_lt _ (by have := maxBytes_lt; have := USize.size_le; omega)

/-- Whether a buffer of `2^k r` pairs of words fits, `2^k r 16 ≤ maxBytes`, for `k ≤ 32`, `r ≤ 4`. -/
@[inline, expose] public def nttBufFits (k r : Nat) : Bool :=
  ((1 : UInt64) <<< k.toUInt64) * r.toUInt64 * 16 ≤ maxBytes.toUInt64

public theorem nttBufFits_iff (k r : Nat) (hk : k ≤ 32) (hr : r ≤ 4) :
    nttBufFits k r = true ↔ 2 ^ k * r * 16 ≤ maxBytes := by
  have hp : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hk
  have : 2 ^ k * r ≤ 2 ^ 32 * 4 := Nat.mul_le_mul hp hr
  have e16 : (16 : UInt64).toNat = 16 := rfl
  have e : (((1 : UInt64) <<< k.toUInt64) * r.toUInt64 * 16).toNat = 2 ^ k * r * 16 := by
    rw [UInt64.toNat_mul, toNat_one_shl_mul k r hk hr, e16]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [nttBufFits, decide_eq_true_eq, UInt64.le_iff_toNat_le, e, maxBytes_toUInt64]

/--
The product of `x[xo, xo + nx)` and `y[yo, yo + ny)` by the truncated transform of length
`3 2^(k-2)`, in `nx + ny` words, or `none` if the sizes are out of range.
-/
@[inline, expose] public def nttMul3 (x : BigNat) (xo nx : USize) (hx : xo.toNat + nx.toNat ≤ x.n)
    (y : BigNat) (yo ny : USize) (hy : yo.toNat + ny.toNat ≤ y.n) (sq : Bool) (r k b : Nat) :
    Option BigNat :=
  let cx := nttCount nx.toNat b
  let cy := nttCount ny.toNat b
  if h : ntt3Fits nx.toNat ny.toNat r k b ∧ nttBufFits k r ∧
      (nx.toNat + ny.toNat) * 8 ≤ maxBytes then
    have hkr : k ≤ 32 ∧ r ≤ 4 := by
      have : nttPrimes = 4 := rfl
      simp only [ntt3Fits, Bool.and_eq_true, decide_eq_true_eq] at h; omega
    have hbuf : 2 ^ k * r * 16 ≤ maxBytes := (nttBufFits_iff k r hkr.1 hkr.2).mp h.2.1
    have hk : 2 ^ (k - 1) * 16 ≤ maxBytes := by
      have : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      have : 2 ^ k * 16 ≤ 2 ^ k * r * 16 := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by
        simp [ntt3Fits] at h; omega))
      omega
    have hsz : 2 ^ (k - 1) < USize.size := by have := maxBytes_lt; omega
    let half := pow2USize (k - 1)
    have ehalf : half.toNat = 2 ^ (k - 1) := pow2USize_toNat (k - 1) (by omega) hsz
    have h1 : 1 < half.toNat := by
      rw [ehalf]; have : 4 ≤ k := by simp [ntt3Fits] at h; omega
      exact Nat.one_lt_two_pow (by omega)
    let L3 := 3 * pow2USize (k - 2)
    have hres : (2 ^ k * r) * 8 ≤ maxBytes := by omega
    have hrs : 2 ^ k * r < USize.size := by have := maxBytes_lt; omega
    let res := convAll3 x xo nx hx y yo ny hy sq b.toUInt64 (USize.ofNat b) k half
      (by rw [ehalf]; exact hk) h1 r L3
      (zeros (pow2MulUSize k r) (by rw [pow2MulUSize_toNat k r hkr.1 hkr.2 hrs]; exact hres)) r
    have hn : (nx + ny).toNat * 8 ≤ maxBytes := by
      rw [toNat_add_of_lt_size (by have := maxBytes_lt; omega)]; exact h.2.2
    some (hornerAll (garnerAll res L3 r 0) L3 (USize.ofNat (cx + cy - 1)) (USize.ofNat b)
      (zeros (nx + ny) hn) r)
  else none

/--
The product of `x[xo, xo + nx)` and `y[yo, yo + ny)` (of `x` with itself when `sq`) by the
transforms, in `nx + ny` words, or `none` if the sizes are out of range.
-/
@[expose] public def nttMul (x : BigNat) (xo nx : USize) (hx : xo.toNat + nx.toNat ≤ x.n)
    (y : BigNat) (yo ny : USize) (hy : yo.toNat + ny.toNat ≤ y.n) (sq : Bool) : Option BigNat :=
  let (r, k, b, tr) := nttParams nx.toNat ny.toNat
  if tr then nttMul3 x xo nx hx y yo ny hy sq r k b else
  let cx := nttCount nx.toNat b
  let cy := nttCount ny.toNat b
  if h : nttFits nx.toNat ny.toNat r k b ∧ nttBufFits k r ∧
      (nx.toNat + ny.toNat) * 8 ≤ maxBytes then
    have hkr : k ≤ 32 ∧ r ≤ 4 := by
      have : nttPrimes = 4 := rfl
      simp only [nttFits, Bool.and_eq_true, decide_eq_true_eq] at h; omega
    have hbuf : 2 ^ k * r * 16 ≤ maxBytes := (nttBufFits_iff k r hkr.1 hkr.2).mp h.2.1
    have hk : 2 ^ (k - 1) * 16 ≤ maxBytes := by
      have : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      have : 2 ^ k * 16 ≤ 2 ^ k * r * 16 := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by
        simp [nttFits] at h; omega))
      omega
    have hsz : 2 ^ (k - 1) < USize.size := by have := maxBytes_lt; omega
    let half := pow2USize (k - 1)
    have ehalf : half.toNat = 2 ^ (k - 1) := pow2USize_toNat (k - 1) (by omega) hsz
    have h1 : 0 < half.toNat := by rw [ehalf]; exact Nat.two_pow_pos _
    let L := half + half
    have hres : (2 ^ k * r) * 8 ≤ maxBytes := by omega
    have hrs : 2 ^ k * r < USize.size := by have := maxBytes_lt; omega
    let res := convAll x xo nx hx y yo ny hy sq b.toUInt64 (USize.ofNat b) (USize.ofNat cx)
      (USize.ofNat cy) k half (by rw [ehalf]; exact hk) h1 r
      (zeros (pow2MulUSize k r) (by rw [pow2MulUSize_toNat k r hkr.1 hkr.2 hrs]; exact hres)) r
    have hn : (nx + ny).toNat * 8 ≤ maxBytes := by
      rw [toNat_add_of_lt_size (by have := maxBytes_lt; omega)]; exact h.2.2
    some (hornerAll (garnerAll res L r 0) L (USize.ofNat (cx + cy - 1)) (USize.ofNat b)
      (zeros (nx + ny) hn) r)
  else none

/-! ## Products modulo `2^(64 N) - 1`

The cyclic convolution of length `L` of the coefficients of `x` and `y` gives the product modulo
`2^(bits L) - 1` from operands below `2^(bits L)`, at the cost of a product of `bits L / 64` words
rather than of `x.n + y.n`.
-/

/--
Whether `r` primes, length `2^k` and `bits`-bit coefficients fit a cyclic product modulo
`2^(bits 2^k) - 1`: one more bit than `nttFits`, as each coefficient of the product is the sum of
two coefficients of the linear convolution.
-/
@[inline, expose] public def nttCycFits (r k bits : Nat) : Bool :=
  3 ≤ r && r ≤ nttPrimes && 6 ≤ k && k ≤ 32 && 0 < bits && bits ≤ 124 &&
    2 * bits + k + 2 ≤ 62 * r

/-- The least number of primes, from `3`, for which a cyclic product fits, or `0`. -/
@[inline, expose] public def nttCycPrimesFor (k bits : Nat) : Nat :=
  if nttCycFits 3 k bits then 3 else if nttCycFits 4 k bits then 4 else 0

/--
The search over the lengths `2^k, …, 2^32` for the least work `r 2^k (k + 4)`, in `UInt64`s as
`nttSearch`, for `s = 64 n` bits.
-/
@[expose] public def nttCycSearch (s : UInt64) (k : Nat) (best : Nat × Nat × Nat) (cost : UInt64) :
    Nat × Nat × Nat :=
  if k ≤ 32 then
    let L : UInt64 := 1 <<< k.toUInt64
    let b := (s + L - 1) / L
    let bits := if b ≤ 124 then b.toNat else 0
    let r := nttCycPrimesFor k bits
    let c := nttWork r k false
    if r ≠ 0 ∧ (cost = 0 ∨ c < cost) then nttCycSearch s (k + 1) (r, k, bits) c
    else nttCycSearch s (k + 1) best cost
  else best
termination_by 33 - k

/--
`(r, k, bits)`: the parameters of a cyclic product modulo `2^(bits 2^k) - 1` with
`64 n ≤ bits 2^k`, or `r = 0`.
-/
@[inline, expose] public def nttCycParams (n : Nat) : Nat × Nat × Nat :=
  nttCycSearch (64 * n.toUInt64) 6 (0, 0, 0) 0

public theorem toNat_bits_shl (k bits : Nat) (hk : k ≤ 32) (hb : bits ≤ 124) :
    (bits.toUInt64 <<< k.toUInt64).toNat = bits * 2 ^ k := by
  have hp : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hk
  have : bits * 2 ^ k ≤ 124 * 2 ^ 32 := Nat.mul_le_mul hb hp
  have hb' := toNat_toUInt64_of_lt bits (by omega)
  rw [toNat_shl_of_lt _ k (by omega) (by rw [hb']; omega), hb']

/-- The number of words of the result of a cyclic product, `bits 2^k / 64 + 4`. -/
@[inline, expose] public def cycWords (k bits : Nat) : UInt64 := (bits.toUInt64 <<< k.toUInt64) / 64 + 4

public theorem cycWords_toNat (k bits : Nat) (hk : k ≤ 32) (hb : bits ≤ 124) :
    (cycWords k bits).toNat = bits * 2 ^ k / 64 + 4 := by
  have hp : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hk
  have : bits * 2 ^ k ≤ 124 * 2 ^ 32 := Nat.mul_le_mul hb hp
  have e4 : (4 : UInt64).toNat = 4 := rfl
  have e64 : (64 : UInt64).toNat = 64 := rfl
  rw [cycWords, UInt64.toNat_add, UInt64.toNat_div, toNat_bits_shl k bits hk hb, e4, e64,
    Nat.mod_eq_of_lt (show bits * 2 ^ k / 64 + 4 < 2 ^ 64 by omega)]

/-- Whether the result of a cyclic product fits, `(bits 2^k / 64 + 4) 8 ≤ maxBytes`. -/
@[inline, expose] public def cycWordsFit (k bits : Nat) : Bool := cycWords k bits * 8 ≤ maxBytes.toUInt64

public theorem cycWordsFit_iff (k bits : Nat) (hk : k ≤ 32) (hb : bits ≤ 124) :
    cycWordsFit k bits = true ↔ (bits * 2 ^ k / 64 + 4) * 8 ≤ maxBytes := by
  have hp : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hk
  have : bits * 2 ^ k ≤ 124 * 2 ^ 32 := Nat.mul_le_mul hb hp
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have e : (cycWords k bits * 8).toNat = (bits * 2 ^ k / 64 + 4) * 8 := by
    rw [UInt64.toNat_mul, cycWords_toNat k bits hk hb, e8]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [cycWordsFit, decide_eq_true_eq, UInt64.le_iff_toNat_le, e, maxBytes_toUInt64]

/--
A number congruent to `x y` modulo `2^(bits 2^k) - 1`, for `x` and `y` below `2^(bits 2^k)`, by
the cyclic convolution of length `2^k` modulo `r` primes; `none` if the parameters do not fit.
-/
@[expose] public def nttMulCyc (x y : BigNat) (r k bits : Nat) : Option BigNat :=
  let cx := nttCount x.n bits
  let cy := nttCount y.n bits
  if h : nttCycFits r k bits ∧ 0 < x.n ∧ 0 < y.n ∧ cx ≤ 1 <<< k ∧ cy ≤ 1 <<< k ∧
      nttBufFits k r ∧ cycWordsFit k bits then
    have hkr : k ≤ 32 ∧ r ≤ 4 ∧ bits ≤ 124 := by
      have : nttPrimes = 4 := rfl
      simp only [nttCycFits, Bool.and_eq_true, decide_eq_true_eq] at h; omega
    have hbuf : 2 ^ k * r * 16 ≤ maxBytes := by
      obtain ⟨-, -, -, -, -, hb, -⟩ := h; exact (nttBufFits_iff k r hkr.1 hkr.2.1).mp hb
    have hwm : (bits * 2 ^ k / 64 + 4) * 8 ≤ maxBytes := by
      obtain ⟨-, -, -, -, -, -, hw⟩ := h; exact (cycWordsFit_iff k bits hkr.1 hkr.2.2).mp hw
    have hk : 2 ^ (k - 1) * 16 ≤ maxBytes := by
      have : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      have : 2 ^ k * 16 ≤ 2 ^ k * r * 16 := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by
        simp [nttCycFits] at h; omega))
      omega
    have hsz : 2 ^ (k - 1) < USize.size := by have := maxBytes_lt; omega
    let half := pow2USize (k - 1)
    have ehalf : half.toNat = 2 ^ (k - 1) := pow2USize_toNat (k - 1) (by omega) hsz
    have h1 : 0 < half.toNat := by rw [ehalf]; exact Nat.two_pow_pos _
    let L := half + half
    have hres : (2 ^ k * r) * 8 ≤ maxBytes := by omega
    have hrs : 2 ^ k * r < USize.size := by have := maxBytes_lt; omega
    let res := convAll x 0 x.usize (by simp [usize_toNat]) y 0 y.usize (by simp [usize_toNat])
      false bits.toUInt64 (USize.ofNat bits) (USize.ofNat cx) (USize.ofNat cy) k half
      (by rw [ehalf]; exact hk) h1 r
      (zeros (pow2MulUSize k r) (by rw [pow2MulUSize_toNat k r hkr.1 hkr.2.1 hrs]; exact hres)) r
    have hw : (cycWords k bits).toNat < USize.size := by
      rw [cycWords_toNat k bits hkr.1 hkr.2.2]; have := maxBytes_lt; omega
    some (hornerAll (garnerAll res L r 0) L L (USize.ofNat bits)
      (zeros (cycWords k bits).toUSize
        (by rw [toNat_toUSize_of_lt' _ hw, cycWords_toNat k bits hkr.1 hkr.2.2]; exact hwm)) r).normalize
  else none

end Lean.Runtime.Big
