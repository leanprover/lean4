/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Ullrich
-/
module

prelude
public import Init.Data.Nat.Big.Div

/-!
# Big natural numbers: decimal parsing and printing

Parsing by chunks of nine digits, and by divide and conquer for long strings; printing by chunks
of nine digits, and by divide and conquer for long numbers.
-/

set_option compiler.extract_closed false

namespace Lean.Runtime.Big

open BigNat

/-! ## Parsing -/

public structure DecimalState where
  acc : BigNat
  chunk : UInt32
  ndig : UInt32

@[expose] public def ofDecimalStep (st : DecimalState) (c : UInt8) : Res DecimalState := do
  if '0'.toUInt8 ≤ c && c ≤ '9'.toUInt8 then
    let chunk := st.chunk * 10 + (c - '0'.toUInt8).toUInt32
    if st.ndig + 1 == 9 then return ⟨← mulAddSmall st.acc 1000000000 chunk.toUInt64, 0, 0⟩
    else return ⟨st.acc, chunk, st.ndig + 1⟩
  else return st

@[expose] public def ofDecimalLoop (b : ByteArray) (stop i : Nat) (st : DecimalState) :
    Res DecimalState :=
  if h : i < stop ∧ i < b.size then do ofDecimalLoop b stop (i + 1) (← ofDecimalStep st b[i])
  else pure st
termination_by stop - i

@[expose] public def pow10 (n acc : UInt32) : UInt32 := if h : n = 0 then acc else pow10 (n - 1) (acc * 10)
termination_by n.toNat
decreasing_by
  have : n.toNat ≠ 0 := fun h' => h (UInt32.toNat_inj.mp (by simpa using h'))
  rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega

/-- Parses the decimal digits among the bytes `b[lo, lo + len)`, ignoring all other bytes. -/
@[expose] public def ofDigits (b : ByteArray) (lo len : Nat) : Res BigNat := do
  let st ← ofDecimalLoop b (lo + len) lo ⟨BigNat.empty, 0, 0⟩
  mulAddSmall st.acc (pow10 st.ndig 1).toUInt64 st.chunk.toUInt64

/-! ## Printing -/

/-- Pushes the base-`10^9` digits of `a` to `acc`, least significant first, two at a time. -/
@[expose] public def chunksLoop (a : BigNat) (acc : Array UInt32) : Array UInt32 := Id.run do
  let mut a := a
  let mut acc := acc
  while a.usize != 0 do
    let p := divModSmall a 1000000000000000000
    acc := acc.push (p.2 % 1000000000).toUInt32
    if p.1.usize != 0 || p.2 ≥ 1000000000 then
      acc := acc.push (p.2 / 1000000000).toUInt32
    a := p.1
  return acc

/-- The decimal representation of the number with the base-`10^9` chunks `chunks`, lowest first. -/
@[expose] public def renderDecimal (chunks : Array UInt32) : String :=
  if chunks.isEmpty then "0" else
    let top := toString chunks.back!
    chunks.pop.foldr (init := top) fun c s =>
      let d := toString c
      s ++ "".pushn '0' (9 - d.length) ++ d


/-! ## Printing -/

/-- Below this many digits, `chunksRec` converts by repeated division by `10^18`. -/
@[expose] public def decimalBasecaseDigits : Nat := 64

/-- Below this many digits, `toDecimal` converts by repeated division by `10^18` alone. -/
@[expose] public def decimalSplitDigits : Nat := 160

/-- Extends `acc`, which ends in a power of `10^9`, by squares that have at most `n` digits. -/
@[expose] public def decimalPows (n : Nat) : Nat → Array BigNat → Res (Array BigNat)
  | 0, acc => pure acc
  | fuel + 1, acc =>
    let p := acc.back!
    if 2 * p.n ≤ n && (2 * p.n + 1) * 8 ≤ maxBytes then do decimalPows n fuel (acc.push (← mul p p))
    else pure acc

/-- Pushes the base-`10^9` chunks of `a` to `acc`, padded with zeros to at least `len` chunks. -/
@[expose] public def chunksPadded (a : BigNat) (len : Nat) (acc : Array UInt32) : Array UInt32 :=
  let target := acc.size + len
  let acc := chunksLoop a acc
  acc ++ Array.replicate (target - acc.size) 0

/--
Pushes the base-`10^9` chunks of `a` to `acc`, padded with zero chunks to at least `len` chunks. At
level `i + 1`, splits `a` by `pows[i]`, which is `10^(9 * 2^i)`, and converts both halves at level
`i`, the low one padded to `2^i` chunks unless the high one is zero.
-/
@[expose] public def chunksRec (pows : Array BigNat) :
    Nat → BigNat → Nat → Array UInt32 → Res (Array UInt32)
  | 0, a, len, acc => pure (chunksPadded a len acc)
  | i + 1, a, len, acc =>
    if h : i < pows.size ∧ decimalBasecaseDigits ≤ a.n ∧ (a.n + 3) * 8 ≤ maxBytes then do
      let p ← divMod a pows[i]
      if p.1.usize == 0 then chunksRec pows i p.2 len acc
      else chunksRec pows i p.1 (len - 2 ^ i) (← chunksRec pows i p.2 (2 ^ i) acc)
    else pure (chunksPadded a len acc)

/-- The decimal representation of `a`. -/
@[expose] public def toDecimal (a : BigNat) : Res String :=
  if a.n < decimalSplitDigits then pure (renderDecimal (chunksLoop a #[])) else do
    let pows ← decimalPows a.n 64 #[ofUInt64 1000000000]
    return renderDecimal (← chunksRec pows pows.size a 0 #[])

/-! ## Parsing -/

/-- Below this many digits, `ofDigitsRec` parses by the chunk loop `ofDigits`. -/
@[expose] public def parseBasecaseDigits : Nat := 1024

/--
Extends `acc`, which ends in `10^(9 * 2^(acc.size - 1))`, by squares until `9 * 2^acc.size` is at
least `len`.
-/
@[expose] public def parsePows (len : Nat) : Nat → Array BigNat → Res (Array BigNat)
  | 0, acc => pure acc
  | fuel + 1, acc =>
    let p := acc.back!
    if 9 <<< acc.size < len && (2 * p.n + 1) * 8 ≤ maxBytes then do
      parsePows len fuel (acc.push (← mul p p))
    else pure acc

/--
The value of the decimal digits `b[lo, lo + len)`. At level `i + 1`, splits off the low
`9 * 2^i` digits, parses both parts at level `i` and combines them with `pows[i]`, which is
`10^(9 * 2^i)`.
-/
@[expose] public def ofDigitsRec (pows : Array BigNat) (b : ByteArray) :
    Nat → Nat → Nat → Res BigNat
  | 0, lo, len => ofDigits b lo len
  | i + 1, lo, len =>
    if h : i < pows.size ∧ parseBasecaseDigits < len then
      let l := 9 <<< i
      if l < len then do
        let hi ← ofDigitsRec pows b i lo (len - l)
        let lw ← ofDigitsRec pows b i (lo + (len - l)) l
        if (hi.n + pows[i].n + lw.n + 2) * 8 ≤ maxBytes then add (← mul hi pows[i]) lw
        else ofDigits b lo len
      else ofDigitsRec pows b i lo len
    else ofDigits b lo len

/-- The value of the decimal digits `b[lo, lo + len)`, which must all be digits. -/
@[expose] public def ofDigitsDC (b : ByteArray) (lo len : Nat) : Res BigNat :=
  if len ≤ parseBasecaseDigits then ofDigits b lo len else do
    let pows ← parsePows len 64 #[ofUInt64 1000000000]
    ofDigitsRec pows b pows.size lo len

end Lean.Runtime.Big
