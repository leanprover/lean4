/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Ullrich
-/
module

prelude
public import Init.Data.Nat.Big.Div
import all Init.Data.ByteArray.Extra
import all Init.Data.ByteArray.Wide

/-!
# Big natural numbers: decimal parsing and printing

Parsing by 38 digits per multiply-add in place, and by balanced divide and conquer with powers of
five for long strings; printing by 19 digits per division by `10^19` into one ASCII buffer, and by
divide and conquer with the powers `10^(19 2^k)` for long numbers.
-/

set_option compiler.extract_closed false

namespace Lean.Runtime.Big

open BigNat

/-! ## Digit-by-digit parsing -/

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

/-! ## Parsing words -/

/-- `acc * 10^k` plus the value of the `k` digits `b[i, i + k)`. -/
@[expose] public def readDigits (b : ByteArray) (i : Nat) : Nat → UInt64 → UInt64
  | 0, acc => acc
  | k + 1, acc => readDigits b (i + 1) k (acc * 10 + (b[i]! - 48).toUInt64)

/-- The value of the four digits at `b[i, i + 4)`. -/
@[inline, expose] public def read4 (b : ByteArray) (i : Nat) : UInt64 :=
  let d0 := (b[i]! - 48).toUInt64
  let d1 := (b[i + 1]! - 48).toUInt64
  let d2 := (b[i + 2]! - 48).toUInt64
  let d3 := (b[i + 3]! - 48).toUInt64
  (d0 * 10 + d1) * 100 + (d2 * 10 + d3)

/-- `readDigits b i 19 0`, four digits at a time. -/
@[inline, expose] public def read19 (b : ByteArray) (i : Nat) : UInt64 :=
  let a := read4 b i
  let a := a * 10000 + read4 b (i + 4)
  let a := a * 10000 + read4 b (i + 8)
  let a := a * 10000 + read4 b (i + 12)
  readDigits b (i + 16) 3 a

/-- The high digit of `10^38`. -/
@[inline, expose] public def ten38Hi : UInt64 := 5421010862427522170

/-- The low digit of `10^38`. -/
@[inline, expose] public def ten38Lo : UInt64 := 687399551400673280

/--
`a[0, len) * 10^38 + c1 * 2^64 + c0` in place, where digits `i` and above are still to do; the high
digits go to `a[len]` and `a[len + 1]`.
-/
@[expose] public def mulAdd38Loop (a : BigNat) (len : USize) (hlen : len.toNat + 2 ≤ a.n) (i : USize)
    (_hi : i.toNat ≤ len.toNat) (c0 c1 : UInt64) : BigNat :=
  if h : i < len then
    have hi' := USize.lt_iff_toNat_lt.mp h
    let x := a.get i (by omega)
    let t := mulAdd x ten38Lo c0 0
    let u := mulAdd x ten38Hi c1 t.2
    mulAdd38Loop (a.set i (by omega) t.1) len (by simp; omega) (i + 1)
      (by rw [toNat_succ_of_lt h]; omega) u.1 u.2
  else
    have h1 : (len + 1).toNat = len.toNat + 1 :=
      toNat_succ_of_lt_size (by have := a.n_lt_size; omega)
    ((a.set len (by omega) c0).set (len + 1) (by rw [n_set, h1]; omega) c1)
termination_by len.toNat - i.toNat
decreasing_by rw [toNat_succ_of_lt h]; omega

@[simp] public theorem n_mulAdd38Loop (a len hlen i hi c0 c1) :
    (mulAdd38Loop a len hlen i hi c0 c1).n = a.n := by
  fun_induction mulAdd38Loop a len hlen i hi c0 c1 <;> simp_all

/-- Multiplies `a[0, len)` by `10^38` and adds the next 38 digits from `b[i, ...)`, `m` times. -/
@[expose] public def parseSteps (b : ByteArray) :
    (m : Nat) → (i : Nat) → (a : BigNat) → (len : USize) → len.toNat + 2 * m ≤ a.n → BigNat
  | 0, _, a, _, _ => a
  | m + 1, i, a, len, h =>
    let hi := read19 b i
    let lo := read19 b (i + 19)
    let c0 := hi * ten19 + lo
    let c1 := UInt64.mulHi hi ten19 + (if c0 < lo then 1 else 0)
    have h2 : (len + 2).toNat = len.toNat + 2 :=
      toNat_add_of_lt_size (by rw [two_usize_toNat]; have := a.n_lt_size; omega) |>.trans
        (by rw [two_usize_toNat])
    parseSteps b m (i + 38) (mulAdd38Loop a len (by omega) 0 (by simp) c0 c1) (len + 2)
      (by rw [n_mulAdd38Loop]; omega)

/--
The value of the decimal digits `b[lo, lo + len)`, which must all be digits: 38 at a time, after the
first `len % 38`, by multiplying in place by `10^38`.
-/
@[expose] public def ofDigitsFast (b : ByteArray) (lo len : Nat) : Res BigNat :=
  let m := len / 38
  if h : (2 * m + 2) * 8 ≤ maxBytes then
    have hk : (2 * m + 2).toUSize.toNat = 2 * m + 2 :=
      natToUSize_toNat_of_lt _ (by have := maxBytes_lt; omega)
    let f := len % 38
    let hi := readDigits b lo (f - 19) 0
    let lw := readDigits b (lo + (f - 19)) (f - (f - 19)) 0
    let c0 := hi * ten19 + lw
    let c1 := UInt64.mulHi hi ten19 + (if c0 < lw then 1 else 0)
    let z := zeros (2 * m + 2).toUSize (by rw [hk]; exact h)
    have hz : z.n = 2 * m + 2 := by simp only [z, n_zeros]; exact hk
    let z' := (z.set 0 (by simp; omega) c0).set 1 (by simp; omega) c1
    have hz' : z'.n = 2 * m + 2 := by simp [z', hz]
    pure (parseSteps b m (lo + f) z' 2 (by rw [hz', two_usize_toNat]; omega)).normalize
  else ofDigits b lo len

/-! ## Decimal buffers -/

public theorem size_uset' (b : ByteArray) (i : USize) (v : UInt8) (h) :
    (b.uset i v h).size = b.size := by
  rcases b with ⟨arr⟩; simp [ByteArray.uset, Array.uset, ByteArray.size]

public theorem getElem_uset' (b : ByteArray) (i : USize) (v : UInt8) (h) (j : Nat)
    (hj : j < (b.uset i v h).size) :
    (b.uset i v h)[j] = if i.toNat = j then v else b[j]'(by rw [size_uset' b] at hj; exact hj) := by
  rcases b with ⟨arr⟩
  simp only [ByteArray.uset, Array.uset, ByteArray.getElem_eq_getElem_data, Array.getElem_set]

public theorem getElem_replicate' (n : Nat) (v : UInt8) (j : Nat) (hj : j < (ByteArray.replicate n v).size) :
    (ByteArray.replicate n v)[j] = v := by
  simp only [ByteArray.replicate, ByteArray.getElem_eq_getElem_data, Array.getElem_replicate]

/--
`L` bytes, all ASCII, for decimal digits written in place; a valid UTF-8 encoding at any time.
-/
public structure DecBuf (L : Nat) where
  bytes : ByteArray
  size_eq : bytes.size = L
  ascii : ∀ i (h : i < bytes.size), bytes[i].toNat < 128

public theorem utf8EncodeChar_ofUInt8 (x : UInt8) (h : x.toNat < 128) :
    String.utf8EncodeChar (Char.ofUInt8 x) = [x] := by
  have h1 : (Char.ofUInt8 x).val.toNat = x.toNat := by simp [Char.ofUInt8]
  simp only [String.utf8EncodeChar, h1, show x.toNat ≤ 0x7f by omega, ↓reduceIte, List.cons.injEq,
    and_true]
  exact UInt8.toNat_inj.mp (by simp)

public theorem flatMap_ofUInt8 (l : List UInt8) (h : ∀ x ∈ l, x.toNat < 128) :
    (l.map Char.ofUInt8).flatMap String.utf8EncodeChar = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.flatMap_cons, utf8EncodeChar_ofUInt8 x (h x (by simp)),
      ih (fun y hy => h y (by simp [hy]))]
    rfl

/-- A byte array of ASCII bytes is valid UTF-8. -/
public theorem isValidUTF8_of_ascii (b : ByteArray) (h : ∀ i (hi : i < b.size), b[i].toNat < 128) :
    b.IsValidUTF8 := by
  refine .intro (b.data.toList.map Char.ofUInt8) ?_
  have hl : ∀ x ∈ b.data.toList, x.toNat < 128 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi' : i < b.size := by rw [← ByteArray.size_data]; simpa using hi
    have := h i hi'
    rw [ByteArray.getElem_eq_getElem_data] at this
    simpa using this
  simp only [List.utf8Encode, flatMap_ofUInt8 _ hl]

/-- The digit byte `48 + d % 10`. -/
@[inline, expose] public def digitByte (d : UInt64) : UInt8 := (d % 10 + 48).toUInt8

public theorem digitByte_toNat (d : UInt64) : (digitByte d).toNat = d.toNat % 10 + 48 := by
  have : d.toNat % 10 < 10 := Nat.mod_lt _ (by decide)
  simp only [digitByte, UInt64.toNat_toUInt8, UInt64.toNat_add, UInt64.toNat_mod]
  simp only [UInt64.reduceToNat]
  omega

/-- Writes the digit `d % 10` at `i`. -/
@[inline, expose] public def DecBuf.write {L : Nat} (s : DecBuf L) (i : USize) (h : i.toNat < L)
    (d : UInt64) : DecBuf L where
  bytes := s.bytes.uset i (digitByte d) (by rw [s.size_eq]; exact h)
  size_eq := by rw [size_uset', s.size_eq]
  ascii := by
    intro j hj
    rw [getElem_uset']
    split
    · rw [digitByte_toNat]; have := Nat.mod_lt d.toNat (show 0 < 10 by decide); omega
    · exact s.ascii _ _

/-- `L` bytes `'0'`. -/
@[inline, expose] public def DecBuf.zeros (L : Nat) : DecBuf L where
  bytes := ByteArray.replicate L 48
  size_eq := size_replicate L 48
  ascii := by
    intro i hi
    rw [getElem_replicate']; decide

/-- Writes the `k` low decimal digits of `d`, the last one at `pos - 1`. -/
@[expose] public def writeDigits {L : Nat} (s : DecBuf L) (pos : USize) (hpos : pos.toNat ≤ L) :
    (k : Nat) → k ≤ pos.toNat → UInt64 → DecBuf L
  | 0, _, _ => s
  | k + 1, hk, d =>
    have h1 : (pos - 1).toNat = pos.toNat - 1 := toNat_pred (by omega)
    writeDigits (s.write (pos - 1) (by omega) d) (pos - 1) (by omega) k (by omega) (d / 10)

/-- The string of the ASCII bytes `s[st, L)`. -/
@[inline, expose] public def DecBuf.toString {L : Nat} (s : DecBuf L) (st : Nat) : String :=
  String.ofByteArray (s.bytes.extract st L) (isValidUTF8_of_ascii _ (by
    intro i hi
    rw [ByteArray.getElem_extract]
    exact s.ascii _ _))

/-- The index of the first byte of `s[i, L - 1)` that is not `'0'`, or `L - 1`. -/
@[expose] public def DecBuf.firstNonzero {L : Nat} (s : DecBuf L) (i : Nat) : Nat :=
  if h : i + 1 < L then
    if s.bytes[i]'(by rw [s.size_eq]; omega) == 48 then s.firstNonzero (i + 1) else i
  else i
termination_by L - i

/-! ## Divide-and-conquer printing -/

/--
Divides the digits `a[0, j)` by `10^19` in place, from the top, where `r` is the remainder so far,
and stores the remainder in digit `sc`.
-/
@[expose] public def div19Loop (a : BigNat) (sc : USize) (hsc : sc.toNat < a.n) (j : USize)
    (hj : j.toNat ≤ sc.toNat) (r : UInt64) : BigNat :=
  if h : 0 < j.toNat then
    have hp := toNat_pred h
    let x := a.get (j - 1) (by omega)
    let q := div19 r x
    div19Loop (a.set (j - 1) (by omega) q) sc (by simp; omega) (j - 1) (by omega) (x - q * ten19)
  else a.set sc hsc r
termination_by j.toNat
decreasing_by omega

@[simp] public theorem n_div19Loop (a sc hsc j hj r) : (div19Loop a sc hsc j hj r).n = a.n := by
  fun_induction div19Loop a sc hsc j hj r <;> simp_all

/--
Writes the digits of `a[0, len)`, 19 per pass, ending before `pos`, by dividing in place by `10^19`;
digit `sc` holds each remainder.
-/
@[expose] public def toDecimalBase {L : Nat} (a : BigNat) (sc : USize) (hsc : sc.toNat < a.n)
    (len : USize) (hlen : len.toNat ≤ sc.toNat) (s : DecBuf L) (pos : USize)
    (hpos : pos.toNat ≤ L) : DecBuf L :=
  if h : 0 < len.toNat ∧ 19 ≤ pos.toNat then
    have hp := toNat_pred h.1
    let a' := div19Loop a sc hsc len hlen 0
    have hn : a'.n = a.n := n_div19Loop ..
    let len' := if a'.get (len - 1) (by omega) == 0 then len - 1 else len
    have hl : len'.toNat ≤ sc.toNat := by simp only [len']; split <;> omega
    have h19 := toNat_sub_toUSize pos 19 h.2
    toDecimalBase a' sc (by omega) len' hl
      (writeDigits s pos hpos 19 h.2 (a'.get sc (by omega))) (pos - (19 : Nat).toUSize) (by omega)
  else s
termination_by pos.toNat
decreasing_by omega

/--
Writes the digits of `a`, zero-padded, ending before `pos`, by `toDecimalBase` on a copy of `a` with a
spare digit for the remainders.
-/
@[expose] public def toDecimalLeaf {L : Nat} (a : BigNat) (s : DecBuf L) (pos : USize)
    (hpos : pos.toNat ≤ L) : Res (DecBuf L) := do
  let c ← if h : (a.n + 1) * 8 ≤ maxBytes then
      pure (zeros (a.usize + 1) (by rw [a.usize_succ_toNat]; exact h))
    else Res.oom ()
  if h : a.n < c.n then
    let c' := copyLoop a a.usize 0 0 a.usize_toNat c (by simp [a.usize_toNat]; omega) (by simp)
    have hc : c'.n = c.n := n_copyLoop ..
    pure (toDecimalBase c' a.usize (by rw [hc, a.usize_toNat]; exact h) a.usize (Nat.le_refl _) s
      pos hpos)
  else pure s

/-- Extends `acc`, which ends in `10^(19 * 2^(acc.size - 1))`, by squares of at most `n + 1` digits. -/
@[expose] public def decimalPows (n : Nat) : Nat → Array BigNat → Res (Array BigNat)
  | 0, acc => pure acc
  | fuel + 1, acc =>
    let p := acc.back!
    if 2 * p.n ≤ n + 1 && (2 * p.n + 1) * 8 ≤ maxBytes then do
      decimalPows n fuel (acc.push (← mul p p))
    else pure acc

/--
The number of decimal digits that level `k` of `toDecimalRec` writes, `19 * 2^k`, if it is below
`2^64`, by a shift rather than `2 ^ k` on `Nat`.
-/
@[inline, expose] public def levelDigits (k : Nat) : UInt64 := (19 : UInt64) <<< k.toUInt64

/-- Whether `19 * 2^k ≤ pos`, without computing `2^k` as a `Nat`. -/
@[inline, expose] public def levelFits (k : Nat) (pos : USize) : Bool :=
  k < 60 && levelDigits k ≤ pos.toUInt64

public theorem levelDigits_toNat (k : Nat) (hk : k < 60) : (levelDigits k).toNat = 19 * 2 ^ k := by
  have hp : 2 ^ k ≤ 2 ^ 59 := Nat.pow_le_pow_right (by decide) (by omega)
  have e19 : (19 : UInt64).toNat = 19 := rfl
  have hlt : (19 : UInt64).toNat * 2 ^ k < 2 ^ 64 := by rw [e19]; omega
  rw [levelDigits, toNat_shl_of_lt 19 k (by omega) hlt, e19]

public theorem levelFits_iff (k : Nat) (pos : USize) :
    levelFits k pos = true ↔ 19 * 2 ^ k ≤ pos.toNat := by
  have hpos : pos.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le pos.toNat_lt_size USize.size_le
  unfold levelFits
  by_cases hk : k < 60
  · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le,
      levelDigits_toNat k hk, USize.toNat_toUInt64]
    exact ⟨fun h => h.2, fun h => ⟨hk, h⟩⟩
  · have : 2 ^ 60 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have : 2 ^ 64 ≤ 19 * 2 ^ 60 := by decide
    rw [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · exact fun h => absurd h.1 hk
    · intro h; omega

public theorem toNat_sub_levelDigits (k : Nat) (pos : USize) (hk : levelFits k pos = true) :
    (pos - (levelDigits k).toUSize).toNat = pos.toNat - 19 * 2 ^ k := by
  have hk' := (levelFits_iff k pos).mp hk
  have h60 : k < 60 := by
    simp only [levelFits, Bool.and_eq_true, decide_eq_true_eq] at hk; exact hk.1
  have hlt : (levelDigits k).toNat < USize.size := by
    rw [levelDigits_toNat k h60]; exact Nat.lt_of_le_of_lt hk' pos.toNat_lt_size
  have e : (levelDigits k).toUSize.toNat = 19 * 2 ^ k := by
    rw [toNat_toUSize_of_lt' _ hlt, levelDigits_toNat k h60]
  rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega)), e]

/--
Writes the digits of `a`, zero-padded, ending before `pos`. At level `k + 1`, splits `a` by
`pows[k]`, which is `10^(19 * 2^k)`, writes the remainder at level `k` and the quotient, unless it is
zero, at level `k` ending `19 * 2^k` digits further left.
-/
@[expose] public def toDecimalRec {L : Nat} (pows : Array BigNat) :
    Nat → BigNat → DecBuf L → (pos : USize) → pos.toNat ≤ L → Res (DecBuf L)
  | 0, a, s, pos, hpos => toDecimalLeaf a s pos hpos
  | k + 1, a, s, pos, hpos =>
    if h : k < pows.size ∧ decimalSplitDigits ≤ a.n ∧ (a.n + 3) * 8 ≤ maxBytes then
      if a.n < pows[k].n then toDecimalRec pows k a s pos hpos
      else if hk : levelFits k pos then do
        let p ← divMod a pows[k]
        let s ← toDecimalRec pows k p.2 s pos hpos
        if p.1.usize == 0 then pure s
        else
          have h' := toNat_sub_levelDigits k pos hk
          toDecimalRec pows k p.1 s (pos - (levelDigits k).toUSize) (by omega)
      else toDecimalLeaf a s pos hpos
    else toDecimalLeaf a s pos hpos

/-- The decimal representation of `a`. -/
@[expose] public def toDecimal (a : BigNat) : Res String :=
  if a.usize == 0 then pure "0" else
  let L := 19 * (a.n + a.n / 63 + 1)
  have hL : L < USize.size := by
    have := a.n_le; have := maxBytes_lt; have := eight_le_maxBytes
    simp only [L]; omega
  have hp : L.toUSize.toNat ≤ L := by rw [natToUSize_toNat_of_lt L hL]; exact Nat.le_refl _
  do
    let s ← if a.n < decimalSplitDigits then toDecimalLeaf a (DecBuf.zeros L) L.toUSize hp
      else do
        let pows ← decimalPows a.n 64 #[ofUInt64 ten19]
        toDecimalRec pows pows.size a (DecBuf.zeros L) L.toUSize hp
    return s.toString (s.firstNonzero 0)

/-! ## Divide-and-conquer parsing -/

/-- `5^k`, for `k ≤ 27`, below `2^64`. -/
@[expose] public def pow5Word : Nat → UInt64
  | 0 => 1
  | k + 1 => 5 * pow5Word k

/--
The powers `5^k` for `ofDigitsRec`, smallest first, each with its exponent `k`: from `5^e` for the
exponents `e, e / 2, e / 4, …` down to one of at most `27`, each the square of the one below, times
`5` for an odd exponent, as long as the squares fit into `maxBytes`. Splitting off `e` digits with
`10^e = 5^e * 2^e` halves the digits at each level, and the powers of five have about two thirds
of the digits of the powers of ten.
-/
@[expose] public def parsePows : Nat → Nat → Res (Array (BigNat × Nat))
  | 0, _ => pure #[]
  | fuel + 1, e =>
    if e ≤ 27 then pure #[(ofUInt64 (pow5Word e), e)]
    else do
      let ps ← parsePows fuel (e / 2)
      match ps.back? with
      | none => pure ps
      | some (p, k) =>
        if (2 * p.n + 2) * 8 ≤ maxBytes then
          let s ← mul p p
          if e % 2 = 1 then pure (ps.push (← mulAddSmall s 5 0, 2 * k + 1))
          else pure (ps.push (s, 2 * k))
        else pure ps

/--
The value of the decimal digits `b[lo, lo + len)`. At level `i + 1`, with `pows[i] = (5^e, e)`,
splits off the low `e` digits, parses both parts at level `i` and combines them as
`hi * 5^e * 2^e + lw`.
-/
@[expose] public def ofDigitsRec (pows : Array (BigNat × Nat)) (b : ByteArray) :
    Nat → Nat → Nat → Res BigNat
  | 0, lo, len => ofDigitsFast b lo len
  | i + 1, lo, len =>
    if h : i < pows.size ∧ parseBasecaseDigits < len then
      let e := pows[i].2
      if e < len then do
        let hi ← ofDigitsRec pows b i lo (len - e)
        let lw ← ofDigitsRec pows b i (lo + (len - e)) e
        if e < maxBytes ∧ (hi.n + pows[i].1.n + e / 64 + lw.n + 2) * 8 ≤ maxBytes then
          add (← shiftLeft (← mul hi pows[i].1) e.toUSize) lw
        else ofDigits b lo len
      else ofDigitsRec pows b i lo len
    else ofDigitsFast b lo len

/--
The value of the decimal digits `b[lo, lo + len)`, which must all be digits: by `ofDigitsRec` with
the powers of five from `len / 2` down, so that the splits are balanced.
-/
@[expose] public def ofDigitsDC (b : ByteArray) (lo len : Nat) : Res BigNat :=
  if len ≤ parseBasecaseDigits then ofDigitsFast b lo len else do
    let pows ← parsePows 64 (len / 2)
    ofDigitsRec pows b pows.size lo len

end Lean.Runtime.Big
