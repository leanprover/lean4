/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Ullrich
-/
module

prelude
public import Init.Data.Nat.Big.Mul.Basecase
public import Init.Data.Nat.Big.Mul.Toom
public import Init.Data.Nat.Big.Ntt
public import Init.Data.Nat.Big.Tuning
import all Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Wide

/-!
# Big natural numbers: multiplication

The choice of the multiplication algorithm by operand sizes, `mulInto`: schoolbook
(`Init.Data.Nat.Big.Mul.Basecase`), Karatsuba, Toom-3 and Toom-4 (`Init.Data.Nat.Big.Mul.Toom`) or
the transforms (`Init.Data.Nat.Big.Ntt`), with squares detected; `mulSmall`, the schoolbook
products of operands below the Karatsuba threshold without that dispatch; and powers. The thresholds
are in `Init.Data.Nat.Big.Tuning`.
-/

set_option compiler.extract_closed false

namespace Lean.Runtime.Big

open BigNat

/-! ## Multiplication -/

/--
`c[co, co + na + nb) := a[ao, ao + na) * b[bo, bo + nb)` by the transforms (`a[ao, ao + na)`
squared when `sq`), or `none` if they do not apply.
-/
@[inline, expose] public def nttInto (a : BigNat) (ao na : USize) (ha : ao.toNat + na.toNat ≤ a.n)
    (b : BigNat) (bo nb : USize) (hb : bo.toNat + nb.toNat ≤ b.n) (sq : Bool) (c : BigNat) (co : USize)
    (hc : co.toNat + na.toNat + nb.toNat ≤ c.n) : Option {c' : BigNat // c'.n = c.n} :=
  match nttMul a ao na ha b bo nb hb sq with
  | some r =>
    have hs : (na + nb).toNat = na.toNat + nb.toNat :=
      toNat_add_of_lt_size (by have := c.n_lt_size'; omega)
    if hr : na.toNat + nb.toNat ≤ r.n then
      some ⟨copyWin c co r 0 (na + nb) (by rw [hs]; simpa using hr) (by rw [hs]; omega), by simp⟩
    else none
  | none => none

/--
`c[co, co + na + nb) := a[ao, ao + na) * b[bo, bo + nb)`, by schoolbook, Karatsuba, Toom-3 or Toom-4
multiplication or the transforms; the other digits of `c` are unchanged.
-/
@[expose] public def mulInto (a : BigNat) (ao na : USize) (ha : ao.toNat + na.toNat ≤ a.n)
    (b : BigNat) (bo nb : USize) (hb : bo.toNat + nb.toNat ≤ b.n) (c : BigNat) (co : USize)
    (hc : co.toNat + na.toNat + nb.toNat ≤ c.n) : {c' : BigNat // c'.n = c.n} :=
  if hab : na < nb then mulInto b bo nb hb a ao na ha c co (by omega)
  else
    have hab' := not_lt_toNat hab
    if h0 : nb = 0 then ⟨zeroWin c co na (by omega), by simp⟩
    else
      have h0' : 0 < nb.toNat := by
        have : nb.toNat ≠ 0 := fun e => h0 (USize.toNat_inj.mp (by simpa using e))
        omega
      if hn : na = nb then
        have hn' : na.toNat = nb.toNat := by rw [hn]
        if eqWin a ao b bo na ha (by omega) na (Nat.le_refl _) then
          if hs : na < sqrKaratsubaThreshold then
            ⟨sqrBaseInto a ao na ha (by omega) c co (by omega), by simp⟩
          else
            have hk' : 4 ≤ na.toNat := Nat.le_trans sqrKaratsubaThreshold_le (not_lt_toNat hs)
            -- `a` for `b`, so that the compiler shares the evaluations of the two operands
            if hs3 : na < sqrToom3Threshold then
              karaInto (n := na)
                (fun x xo nx hx y yo ny hy c co hc _ => mulInto x xo nx hx y yo ny hy c co hc)
                a ao ha a ao ha c co (by omega) (by omega)
            else if hs4 : na < sqrToom4Threshold then
              toom3Into (n := na)
                (fun x xo nx hx y yo ny hy c co hc _ => mulInto x xo nx hx y yo ny hy c co hc)
                a ao ha a ao ha c co (by omega)
                (Nat.le_trans sqrToom3Threshold_le (not_lt_toNat hs3))
            else
              have : 64 ≤ na.toNat := Nat.le_trans sqrToom4Threshold_le (not_lt_toNat hs4)
              match (if na < sqrNttThreshold then none
                  else nttInto a ao na ha a ao na ha true c co (by omega)) with
              | some r => r
              | none =>
                toom4Into (n := na)
                  (fun x xo nx hx y yo ny hy c co hc _ => mulInto x xo nx hx y yo ny hy c co hc)
                  a ao ha a ao ha c co (by omega) this
        else if hk : nb < karatsubaThreshold then
          ⟨mulBaseInto a ao na ha b bo nb hb h0' c co hc, by simp⟩
        else
          have hk' : 4 ≤ nb.toNat := Nat.le_trans karatsubaThreshold_le (not_lt_toNat hk)
          if hs3 : na < toom3Threshold then
            karaInto (n := na)
              (fun x xo nx hx y yo ny hy c co hc _ => mulInto x xo nx hx y yo ny hy c co hc)
              a ao ha b bo (by omega) c co (by omega) (by omega)
          else if hs4 : na < toom4Threshold then
            toom3Into (n := na)
              (fun x xo nx hx y yo ny hy c co hc _ => mulInto x xo nx hx y yo ny hy c co hc)
              a ao ha b bo (by omega) c co (by omega) (Nat.le_trans toom3Threshold_le (not_lt_toNat hs3))
          else
            have : 64 ≤ na.toNat := Nat.le_trans toom4Threshold_le (not_lt_toNat hs4)
            match (if nb < nttThreshold then none
                else nttInto a ao na ha b bo nb hb false c co hc) with
            | some r => r
            | none =>
              toom4Into (n := na)
                (fun x xo nx hx y yo ny hy c co hc _ => mulInto x xo nx hx y yo ny hy c co hc)
                a ao ha b bo (by omega) c co (by omega) this
      else if hk : nb < karatsubaThreshold then
        ⟨mulBaseInto a ao na ha b bo nb hb h0' c co hc, by simp⟩
      else
        have hn' : nb.toNat < na.toNat := by
          have : na.toNat ≠ nb.toNat := fun e => hn (USize.toNat_inj.mp e)
          omega
        match (if nb < nttThreshold then none
            else nttInto a ao na ha b bo nb hb false c co hc) with
        | some r => r
        | none =>
          unbalInto (fun x xo nx hx y yo ny hy c co hc _ => mulInto x xo nx hx y yo ny hy c co hc)
            a ao ha b bo hb c co hc ⟨h0', hn'⟩
termination_by (na.toNat + nb.toNat, if na.toNat < nb.toNat then 1 else 0)
decreasing_by
  · have := USize.lt_iff_toNat_lt.mp hab
    apply Prod.Lex.right'
    · omega
    · simp only [this, ite_true]; split <;> omega
  all_goals (apply Prod.Lex.left; omega)

/--
`a * b` by schoolbook into `prodBuf a b`, for `0 < b.n`. As the buffer is zero, the rows go two at a
time from row `0` when `b` has an even number of digits; otherwise row `0` comes first by itself.
-/
@[inline, expose] public def mulSmallBase (a b : BigNat) (hb : 0 < b.n)
    (h : (a.n + b.n) * 8 ≤ maxBytes) : BigNat :=
  if b.usize &&& 1 == 0 then
    (mulRows a 0 a.usize (by simp [usize_toNat]) b 0 b.usize (by simp [usize_toNat]) (prodBuf a b h)
      0 (by simp [usize_toNat]) 0 (by simp)).normalize
  else
    (mulBaseInto a 0 a.usize (by simp [usize_toNat]) b 0 b.usize (by simp [usize_toNat])
      (by rw [usize_toNat]; exact hb) (prodBuf a b h) 0 (by simp [usize_toNat])).normalize

/--
`a * b` for `b.n ≤ a.n`, by schoolbook without the dispatch of `mulInto`, for operands below
`karatsubaThreshold` digits: one product of words for single digits, the square kernel for equal
operands from `sqrBasecaseThreshold` digits, and `mulSmallBase` otherwise.
-/
@[expose] public def mulSmall (a b : BigNat) (_hab : b.n ≤ a.n) (h : (a.n + b.n) * 8 ≤ maxBytes) :
    BigNat :=
  if hb0 : b.usize = 0 then empty
  else
    have hb : 0 < b.n := by
      have : b.usize.toNat ≠ 0 := fun e => hb0 (USize.toNat_inj.mp (by simpa using e))
      rw [usize_toNat] at this; omega
    if ha1 : a.usize = 1 then
      have ha : a.n = 1 := by rw [← usize_toNat, ha1]; simp
      let x := a.get 0 (by simp; omega)
      let y := b.get 0 (by simp; omega)
      ofWords2 (x * y) (x.mulHi y)
    else if hn : a.usize = b.usize then
      have hn' : a.n = b.n := by rw [← usize_toNat, ← usize_toNat, hn]
      if sqrBasecaseThreshold ≤ a.usize &&
          eqWin a 0 b 0 a.usize (by simp [usize_toNat]) (by rw [hn]; simp [usize_toNat]) a.usize
            (Nat.le_refl _) then
        (sqrBaseInto a 0 a.usize (by simp [usize_toNat]) (by rw [usize_toNat]; omega)
          (prodBuf a b h) 0 (by simp only [n_prodBuf, usize_toNat, USize.toNat_zero]; omega)).normalize
      else mulSmallBase a b hb h
    else mulSmallBase a b hb h

/--
Multiplication: schoolbook, Karatsuba, Toom-3 or Toom-4 depending on the sizes, with squares
detected; aborts if the result would exceed `maxBytes`. Operands below `karatsubaThreshold` digits
go to `mulSmall`, the others to `mulInto`.
-/
@[expose] public def mul (a b : BigNat) : Res BigNat :=
  if h : a.usize + b.usize ≤ maxDigits then
    have h' := (usize_add_le_maxDigits a b).mp h
    if a.usize < karatsubaThreshold && b.usize < karatsubaThreshold then
      if hab : b.usize ≤ a.usize then
        pure (mulSmall a b (by have := USize.le_iff_toNat_le.mp hab; simpa [usize_toNat] using this) h')
      else
        pure (mulSmall b a (by have := not_le_toNat hab; simp only [usize_toNat] at this; omega)
          (by omega))
    else
      pure (mulInto a 0 a.usize (by simp [usize_toNat]) b 0 b.usize (by simp [usize_toNat])
        (prodBuf a b h') 0 (by simp [usize_toNat])).1.normalize
  else Res.oom ()

/-! ## Powers -/

@[expose] public def powLoop (base : BigNat) (e : USize) (acc : BigNat) : Res BigNat :=
  if _h : e = 0 then pure acc else do
    -- parenthesized so that `do` does not move the continuation into the branches
    let acc ← (if e &&& 1 == 1 then mul acc base else pure acc)
    if e == 1 then return acc else powLoop (← mul base base) (e >>> 1) acc
termination_by e.toNat
decreasing_by
  have : e.toNat ≠ 0 := fun h' => _h (USize.toNat_inj.mp (by simpa using h'))
  have e1 : (1 : USize).toNat % System.Platform.numBits = 1 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  rw [USize.toNat_shiftRight, e1, Nat.shiftRight_eq_div_pow]
  omega

@[expose] public def pow (a : BigNat) (e : USize) : Res BigNat := powLoop a e (ofUInt64 1)

end Lean.Runtime.Big
