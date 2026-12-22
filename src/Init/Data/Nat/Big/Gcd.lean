/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

prelude
public import Init.Data.Nat.Big.Gcd.HalfGcd
import all Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Wide

/-!
# Big natural numbers: greatest common divisor

Euclid's algorithm with Lehmer's steps (`Init.Data.Nat.Big.Gcd.Lehmer`), and half-gcd steps
(`Init.Data.Nat.Big.Gcd.HalfGcd`) above `hgcdThreshold` digits, by well-founded recursion; and a
fast path for operands of at most two digits.
-/

set_option compiler.extract_closed false

namespace Lean.Runtime.Big

open BigNat

/-! ## The algorithm -/

/--
A reduction of `a` and `b` with at least two digits whose digit counts differ by at most one: a
step of half-gcd from `hgcdThreshold` digits on, and Lehmer's step below it or if that fails. The
last two numbers are to write the next Lehmer step over, as in `lehmerStep`.
-/
@[expose] public def reduceStep (a b sa sb : BigNat) : Option GcdNext :=
  if b.usize + 1 < a.usize || a.usize + 1 < b.usize then none
  else if hgcdThreshold ≤ maxUsize a b then
    match hgcdStep a b with
    | some (x, y) => some ⟨x, y, sa, sb⟩
    | none => lehmerStep a b sa sb
  else lehmerStep a b sa sb

/--
Panics: a remainder of `divMod` is not below the divisor. `gcdStep` checks this for the termination
of `gcdLoop`; `tests/verif` proves that the check never fails.
-/
@[noinline, expose] public def remainderNotBelowDivisor (_ : Unit) : BigNat :=
  panic! "Nat.gcd: the remainder of a division is not below the divisor"

/--
A step of the greatest common divisor of `a` and `b ≠ 0`: the greatest common divisor itself and `0`
if either has at most one digit, `reduceStep` if it succeeds, and a step of Euclid's algorithm
otherwise. The last two numbers are to write the next Lehmer step over.
-/
@[expose] public def gcdStep (a b sa sb : BigNat) : Res GcdNext :=
  if a.usize ≤ 1 then
    let a0 := low64 a
    if b.usize ≤ 1 then pure ⟨ofUInt64 (gcdDigit a0 (low64 b)), empty, sa, sb⟩
    else if a0 == 0 then pure ⟨b, empty, sa, sb⟩
    else pure ⟨ofUInt64 (gcdDigit a0 (divModSmall b a0).2), empty, sa, sb⟩
  else if b.usize ≤ 1 then
    let b0 := low64 b
    pure ⟨ofUInt64 (gcdDigit b0 (divModSmall a b0).2), empty, sa, sb⟩
  else
    match reduceStep a b sa sb with
    | some p => pure p
    | none =>
      -- the check that the remainder is below the divisor is for the termination of `gcdLoop`
      if cmp a b == .lt then do
        let r := (← divMod b a).2
        if cmp r a == .lt then return ⟨a, r, b, empty⟩
        else return ⟨remainderNotBelowDivisor (), empty, b, empty⟩
      else do
        let r := (← divMod a b).2
        if cmp r b == .lt then return ⟨b, r, a, empty⟩
        else return ⟨remainderNotBelowDivisor (), empty, a, empty⟩

/-! ### Termination

`gcdLoop` checks with `cmp` that each step decreases `(b, a)` lexicographically. `cmpKey` orders
`BigNat`s as `cmp` does, normalized or not, so that the check proves termination.
-/

/-- The digits of `a` below `i` as a number. -/
public noncomputable def cmpLow (a : BigNat) (i : USize) (h : i.toNat ≤ a.n) : Nat :=
  if h0 : 0 < i.toNat then
    (a.get (i - 1) (by rw [toNat_pred h0]; omega)).toNat * 2 ^ (64 * (i.toNat - 1)) +
      cmpLow a (i - 1) (by rw [toNat_pred h0]; omega)
  else 0
termination_by i.toNat
decreasing_by rw [toNat_pred h0]; omega

public theorem cmpLow_lt (a : BigNat) (i : USize) (h : i.toNat ≤ a.n) :
    cmpLow a i h < 2 ^ (64 * i.toNat) := by
  fun_induction cmpLow a i h with
  | case1 i h h0 ih =>
    have hd := (a.get (i - 1) (by rw [toNat_pred h0]; omega)).toNat_lt
    generalize (a.get (i - 1) (by rw [toNat_pred h0]; omega)).toNat = d at *
    rw [toNat_pred h0] at ih
    have e : 2 ^ (64 * i.toNat) = 2 ^ 64 * 2 ^ (64 * (i.toNat - 1)) := by
      rw [← Nat.pow_add]; congr 1; omega
    have : (d + 1) * 2 ^ (64 * (i.toNat - 1)) ≤ 2 ^ 64 * 2 ^ (64 * (i.toNat - 1)) :=
      Nat.mul_le_mul_right _ hd
    rw [Nat.succ_mul] at this
    omega
  | case2 i h h0 => exact Nat.two_pow_pos _

public theorem cmpLow_congr (a : BigNat) {i j : USize} (e : i = j) (hi hj) :
    cmpLow a i hi = cmpLow a j hj := by
  subst e; rfl

public theorem cmpLoop_cmpLow (a b : BigNat) (i : USize) (ha hb) :
    (cmpLoop a b i ha hb = .lt → cmpLow a i ha < cmpLow b i hb) ∧
      (cmpLoop a b i ha hb = .eq → cmpLow a i ha = cmpLow b i hb) := by
  fun_induction cmpLoop a b i ha hb with
  | case1 i ha hb h x y hxy hl =>
    rw [cmpLow, cmpLow]
    simp only [h, ↓reduceDIte]
    have hla := cmpLow_lt a (i - 1) (by rw [toNat_pred h]; omega)
    have := cmpLow_lt b (i - 1) (by rw [toNat_pred h]; omega)
    have hP : 2 ^ (64 * (i - 1).toNat) = 2 ^ (64 * (i.toNat - 1)) := by rw [toNat_pred h]
    rw [hP] at hla this
    generalize cmpLow a (i - 1) _ = la at *
    generalize cmpLow b (i - 1) _ = lb at *
    have hl : (a.get (i - 1) (by rw [toNat_pred h]; omega)).toNat <
        (b.get (i - 1) (by rw [toNat_pred h]; omega)).toNat := UInt64.lt_iff_toNat_lt.mp hl
    have := Nat.mul_le_mul_right (2 ^ (64 * (i.toNat - 1))) hl
    rw [Nat.succ_mul] at this
    exact ⟨fun _ => by omega, nofun⟩
  | case2 => exact ⟨nofun, nofun⟩
  | case3 i ha hb h x y hxy ih =>
    rw [cmpLow, cmpLow]
    simp only [h, ↓reduceDIte]
    have e : x = y := by simpa using hxy
    have e' : (a.get (i - 1) (by rw [toNat_pred h]; omega)).toNat =
        (b.get (i - 1) (by rw [toNat_pred h]; omega)).toNat := congrArg UInt64.toNat e
    rw [e']
    exact ⟨fun hc => by have := ih.1 hc; omega, fun hc => by rw [ih.2 hc]⟩
  | case4 i ha hb h =>
    rw [cmpLow, cmpLow]
    simp only [h, ↓reduceDIte]
    exact ⟨nofun, fun _ => by simp⟩

/-- A key that `cmp` compares: the digit count first, then the digits from the top. -/
public noncomputable def cmpKey (a : BigNat) : Nat := 2 ^ (64 * a.n) + cmpLow a a.usize a.usize_le

public theorem cmpKey_of_cmp (a b : BigNat) :
    (cmp a b = .lt → cmpKey a < cmpKey b) ∧ (cmp a b = .eq → cmpKey a = cmpKey b) := by
  unfold cmp cmpKey
  dsimp only
  split
  · next h =>
    have hn : a.n = b.n := by
      have := congrArg USize.toNat h; rwa [usize_toNat, usize_toNat] at this
    have hc := cmpLoop_cmpLow a b a.usize a.usize_le (by rw [h]; exact b.usize_le)
    rw [cmpLow_congr b h (by rw [h]; exact b.usize_le) b.usize_le] at hc
    rw [hn]
    exact ⟨fun e => by have := hc.1 e; omega, fun e => by have := hc.2 e; omega⟩
  · next h =>
    have hne : a.n ≠ b.n := fun e => h (USize.toNat_inj.mp (by rw [usize_toNat, usize_toNat, e]))
    split
    · next hlt =>
      have hab : a.n < b.n := by
        have := USize.lt_iff_toNat_lt.mp hlt; rwa [usize_toNat, usize_toNat] at this
      have h1 := cmpLow_lt a a.usize a.usize_le
      rw [usize_toNat] at h1
      have h2 : 2 ^ (64 * a.n) * 2 ≤ 2 ^ (64 * b.n) := by
        rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
      exact ⟨fun _ => by omega, nofun⟩
    · exact ⟨nofun, nofun⟩

public theorem n_empty : empty.n = 0 := by simp [BigNat.n, empty, size_replicate]

public theorem cmpKey_empty_lt (b : BigNat) (hb : b.usize ≠ 0) : cmpKey empty < cmpKey b := by
  have h1 := cmpLow_lt empty empty.usize empty.usize_le
  rw [usize_toNat, n_empty] at h1
  have hb1 : 1 ≤ b.n := by
    have : b.usize.toNat ≠ 0 := fun h => hb (USize.toNat_inj.mp (by rw [h]; rfl))
    rw [usize_toNat] at this; omega
  have : 2 ^ 64 ≤ 2 ^ (64 * b.n) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold cmpKey
  rw [n_empty]
  omega

/-- `(x, y)` is below `(a, b)` in the order of `gcdLoop`: `(b, a)` lexicographically by `cmpKey`. -/
public def GcdBelow (x y a b : BigNat) : Prop :=
  cmpKey y < cmpKey b ∨ (cmpKey y = cmpKey b ∧ cmpKey x < cmpKey a)

/-- The check of `lehmerStep` and `hgcdStep`. -/
public theorem gcdBelow_of_check (x y a b : BigNat)
    (h : (cmp x a != .gt && cmp y b != .gt && (cmp x a == .lt || cmp y b == .lt)) = true) :
    GcdBelow x y a b := by
  have hx := cmpKey_of_cmp x a
  have hy := cmpKey_of_cmp y b
  unfold GcdBelow
  revert h hx hy
  cases cmp x a <;> cases cmp y b <;> simp_all <;> omega

public theorem lehmerStep_below (a b sa sb : BigNat) (r : GcdNext)
    (h : lehmerStep a b sa sb = some r) : GcdBelow r.x r.y a b := by
  unfold lehmerStep at h
  split at h
  · split at h
    · next hc =>
      cases Option.some.inj h
      exact gcdBelow_of_check _ _ a b hc
    · exact absurd h (by simp)
  · exact absurd h (by simp)

public theorem hgcdStep_below (a b x y : BigNat) (h : hgcdStep a b = some (x, y)) :
    GcdBelow x y a b := by
  unfold hgcdStep at h
  simp only [bind, Option.bind] at h
  split at h
  · exact absurd h (by simp)
  · dsimp only at h
    split at h
    · exact absurd h (by simp)
    · dsimp only at h
      split at h
      · next hc =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact gcdBelow_of_check _ _ a b hc
      · exact absurd h (by simp)

public theorem reduceStep_below (a b sa sb : BigNat) (r : GcdNext)
    (h : reduceStep a b sa sb = some r) : GcdBelow r.x r.y a b := by
  unfold reduceStep at h
  split at h
  · exact absurd h (by simp)
  split at h
  · split at h
    · rename_i x y hq
      cases Option.some.inj h
      exact hgcdStep_below a b x y hq
    · exact lehmerStep_below a b sa sb r h
  · exact lehmerStep_below a b sa sb r h

/-- Each step of `gcdLoop` decreases `(b, a)`. -/
public theorem gcdStep_below (a b sa sb : BigNat) (hb : b.usize ≠ 0) :
    GcdBelow (gcdStep a b sa sb).get.x (gcdStep a b sa sb).get.y a b := by
  have he := cmpKey_empty_lt b hb
  unfold gcdStep
  dsimp only
  split
  · split
    · exact Or.inl he
    · split
      · exact Or.inl he
      · exact Or.inl he
  · split
    · exact Or.inl he
    · split
      · next p hp => exact reduceStep_below a b sa sb p hp
      · split
        · next hab =>
          have hab := (cmpKey_of_cmp a b).1 (by simpa using hab)
          simp only [Res.bind_get]
          split
          · next hr => exact Or.inl (Nat.lt_trans ((cmpKey_of_cmp _ _).1 (by simpa using hr)) hab)
          · exact Or.inl he
        · simp only [Res.bind_get]
          split
          · next hr => exact Or.inl ((cmpKey_of_cmp _ _).1 (by simpa using hr))
          · exact Or.inl he

/--
The greatest common divisor, by `gcdStep` until `b` is `0`; Lehmer steps write over `sa` and `sb`.
-/
@[expose] public def gcdLoop (a b sa sb : BigNat) : Res BigNat :=
  if _hb : b.usize = 0 then pure a
  else do
    let r ← (gcdStep a b sa sb).attach
    gcdLoop r.1.x r.1.y r.1.sx r.1.sy
termination_by (cmpKey b, cmpKey a)
decreasing_by
  rw [r.2]
  rcases gcdStep_below a b sa sb ‹_› with h | ⟨e, h⟩
  · exact Prod.Lex.left _ _ h
  · rw [e]; exact Prod.Lex.right _ h

/-! ## The gcd -/

/--
The greatest common divisor: by `gcd21` if both operands have at most two digits and its result is
not `0`, and otherwise by `gcdLoop`.
-/
@[expose] public def gcd (a b : BigNat) : Res BigNat :=
  if a.usize ≤ 2 && b.usize ≤ 2 then
    let g := gcd21 gcd21Fuel (getOr0 a 1) (getOr0 a 0) (getOr0 b 1) (getOr0 b 0)
    if g != 0 then pure (ofUInt64 g) else gcdLoop a b a b
  else gcdLoop a b a b

end Lean.Runtime.Big
