/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joachim Breitner
-/
module

prelude
public import LeanExport.Scan.Records
import Init.Data.String.TakeDrop
import Init.Omega

public section

/-!
# The line scanner for the export format

`scanLineFwd` decodes one line of the NDJSON export format (written by `LeanExport.Basic`) from a
`ByteArray` into a record of `LeanExport.Scan.Records`, and reports where the next line begins. It
builds no line `String`, no JSON tree and no key map.

**What it reads.** A line is a JSON text (RFC 8259, integer numbers only) whose value the format's
schema decodes into a record; the scanner does both at once, in one pass, directed by the schema.
That this is exactly "standard JSON, then the schema" is proved in the test suite
(`scanLineFwd_ok_iff` and `scanLineFwd_err_iff` in `tests/verif/Verif/LeanExport/Proof/Line.lean`,
against the RFC 8259 grammar `tests/verif/Verif/LeanExport/Spec/JsonText.lean` and the schema
`tests/verif/Verif/LeanExport/Spec/Schema.lean`). Duplicate keys, unknown keys, missing keys,
strings that are not valid UTF-8 or that escape a lone surrogate are all errors. The error tags and
positions are the scanner's own diagnostics: the theorems say when a line fails, not how it reports
it.

**Total and first-order.** Every function here is total and explicitly recursive, with no
`partial`, no `IO` and no local closure; an error is a position and a static tag.

**Termination is the position.** Every loop advances into a fixed array, so `b.size - i.toNat`
decreases: the one-byte steps by `usizeStep`, and a step over a value a sub-scanner consumed by an
explicit `i < j` guard. A guard that fails is `noProgress`, which is unreachable since a scanner
consumes at least the byte it dispatched on.

**Positions are `USize`**, so the loops compile to machine-word arithmetic and unchecked byte reads.

**What the bytes cost.** A digit run is scanned twice, once for its extent and once for its value,
which keeps reading a `Nat` allocation-free; a run of at most 18 digits accumulates in a machine word.
A key is classified by its first byte and its length, which leaves at most four candidates, and then
one unrolled compare of the rest against byte literals. A key or a fixed spelling written with escapes
takes a slow path that decodes it (`keyOfMember`, `scanBinderInfo`, `scanHints`, `scanQuotedNat`).
-/

namespace LeanExport.Scan

/-! ## The bounds kit -/

/-- A `USize` position inside the array indexes it. -/
theorem usizeInBounds (b : ByteArray) (i : USize) (h : i < b.usize) : i.toNat < b.size := by
  have h' := USize.lt_iff_toNat_lt.mp h
  simp only [ByteArray.usize, Nat.toUSize] at h'
  exact Nat.lt_of_lt_of_le h' (Nat.mod_le _ _)

/-- Stepping a position inside the array cannot wrap. -/
theorem usizeStep (b : ByteArray) (i : USize) (h : i < b.usize) : (i + 1).toNat = i.toNat + 1 := by
  have h' := USize.lt_iff_toNat_lt.mp h
  have hb : b.usize.toNat < USize.size := b.usize.toFin.isLt
  have : i.toNat + 1 < USize.size := by omega
  simp [USize.toNat_add, Nat.mod_eq_of_lt this]

/--
The byte at `i`, or `0` past the end.  A NUL byte never occurs in
the format, so `0` is a safe "nothing here" and lookahead needs no
bounds proof at the call site.
-/
@[inline]
def byteAt (b : @& ByteArray) (i : USize) : UInt8 :=
  if h : i < b.usize then b.uget i (usizeInBounds b i h) else 0

/--
JSON whitespace inside a line (a newline ends the line, so it is
not one here).
-/
@[inline]
def isWs (c : UInt8) : Bool := c == ' '.toUInt8 || c == '\t'.toUInt8 || c == '\r'.toUInt8

@[inline]
def isDigit (c : UInt8) : Bool := '0'.toUInt8 ≤ c ∧ c ≤ '9'.toUInt8

/-- The first non-whitespace position at or after `i`. -/
def skipWs (b : @& ByteArray) (i : USize) : USize :=
  if h : i < b.usize then
    if isWs (b.uget i (usizeInBounds b i h)) then skipWs b (i + 1) else i
  else
    i
termination_by b.size - i.toNat
decreasing_by have := usizeInBounds b i h; have := usizeStep b i h; omega

/--
The position after the decimal digit run at `i`; `i` itself when
there is no digit there.
-/
def skipDigits (b : @& ByteArray) (i : USize) : USize :=
  if h : i < b.usize then
    if isDigit (b.uget i (usizeInBounds b i h)) then skipDigits b (i + 1) else i
  else
    i
termination_by b.size - i.toNat
decreasing_by have := usizeInBounds b i h; have := usizeStep b i h; omega

/--
The value of the decimal digit run at `i`.  `Nat` accumulation, so
a literal too large for a machine word overflows into GMP by itself.
-/
def readNat (b : @& ByteArray) (i : USize) (acc : Nat) : Nat :=
  if h : i < b.usize then
    let c := b.uget i (usizeInBounds b i h)
    if isDigit c then readNat b (i + 1) (acc * 10 + (c.toNat - 48)) else acc
  else
    acc
termination_by b.size - i.toNat
decreasing_by have := usizeInBounds b i h; have := usizeStep b i h; omega

/--
The position of the closing quote of the string whose *contents*
start at `j`; `0` when it is unterminated or holds a raw control byte,
before or after a backslash (a newline ends the line, inside a string
too) — `0` is not a possible answer, a closing quote is at
least one byte past the opening one.
-/
def strClose (b : @& ByteArray) (j : USize) : USize :=
  if h : j < b.usize then
    let c := b.uget j (usizeInBounds b j h)
    if c == 34 then
      j
    else if c == 92 then
      if h2 : j + 1 < b.usize then
        if b.uget (j + 1) (usizeInBounds b (j + 1) h2) < 32 then
          0
        else
          strClose b (j + 1 + 1)
      else
        0
    else if c < 32 then
      0
    else
      strClose b (j + 1)
  else
    0
termination_by b.size - j.toNat
decreasing_by
  · have := usizeInBounds b j h
    have := usizeStep b j h
    have := usizeStep b (j + 1) h2
    omega
  · have := usizeInBounds b j h; have := usizeStep b j h; omega

/-!
## Keys

A key is classified by its first byte and its length together — the
length is what keeps `"i"` from being mistaken for `"ie"` — and then
by an inline compare of the bytes between the two.  `keyEnd` gives
the position after the key without a second scan.
-/

/-- The bytes of `lit` from `k` on match `b` from `i` on. -/
def matchLit (b : @& ByteArray) (i : USize) (lit : @& ByteArray) (k : USize) : Bool :=
  if hk : k < lit.usize then
    if h : i < b.usize then
      b.uget i (usizeInBounds b i h) == lit.uget k (usizeInBounds lit k hk)
        && matchLit b (i + 1) lit (k + 1)
    else
      false
  else
    true
termination_by lit.size - k.toNat
decreasing_by have := usizeInBounds lit k hk; have := usizeStep lit k hk; omega

/--
The position of the closing quote of the key whose *contents*
start at `j`; `0` when there is none within the line.  A key of the
format is plain ASCII, and the scan to its quote is the loop here; a
backslash hands over to `strClose`, which steps over escapes.  The
length it yields is what narrows the classification below to at most
a handful of candidates.
-/
def keyEnd (b : @& ByteArray) (j : USize) : USize :=
  if h : j < b.usize then
    let c := b.uget j (usizeInBounds b j h)
    if c == 34 then
      j
    else if c == 92 then
      strClose b j
    else if c < 32 then
      0
    else
      keyEnd b (j + 1)
  else
    0
termination_by b.size - j.toNat
decreasing_by have := usizeInBounds b j h; have := usizeStep b j h; omega

/-!
### The key tails, compared inline

A key's remaining bytes are compared by an unrolled chain of `byteAt`
equalities against `UInt8` LITERALS, not against a `ByteArray` built
from a `String` constant: a string literal in this position is a heap
object the code generator materialises through a `lean_obj_once` cell
on first use and then walks with a call, and the classifier runs once
per key of every line.  `byteAt` reads `0` past the end of the array
and no key byte is `0`, so a chain that runs off the line is `false` —
exactly what a literal compare against a short line gives.
-/

/-- The byte at `i` is `c0`. -/
@[inline]
def lit1 (b : @& ByteArray) (i : USize) (c0 : UInt8) : Bool := byteAt b i == c0

/-- The two bytes from `i` on are `c0` and `c1`. -/
@[inline]
def lit2 (b : @& ByteArray) (i : USize) (c0 c1 : UInt8) : Bool :=
  byteAt b i == c0 && byteAt b (i + 1) == c1

/-- The 3 bytes from `i` on are `c0` … `c2`. -/
@[inline]
def lit3 (b : @& ByteArray) (i : USize) (c0 c1 c2 : UInt8) : Bool :=
  byteAt b i == c0 && byteAt b (i + 1) == c1 && byteAt b (i + 2) == c2

/-- The 4 bytes from `i` on are `c0` … `c3`. -/
@[inline]
def lit4 (b : @& ByteArray) (i : USize) (c0 c1 c2 c3 : UInt8) : Bool :=
  byteAt b i == c0 && byteAt b (i + 1) == c1 && byteAt b (i + 2) == c2 && byteAt b (i + 3) == c3

/-- The 5 bytes from `i` on are `c0` … `c4`. -/
@[inline]
def lit5 (b : @& ByteArray) (i : USize) (c0 c1 c2 c3 c4 : UInt8) : Bool :=
  byteAt b i == c0 && byteAt b (i + 1) == c1 && byteAt b (i + 2) == c2 && byteAt b (i + 3) == c3
    && byteAt b (i + 4) == c4

/-- The 6 bytes from `i` on are `c0` … `c5`. -/
@[inline]
def lit6 (b : @& ByteArray) (i : USize) (c0 c1 c2 c3 c4 c5 : UInt8) : Bool :=
  byteAt b i == c0 && byteAt b (i + 1) == c1 && byteAt b (i + 2) == c2 && byteAt b (i + 3) == c3
    && byteAt b (i + 4) == c4 && byteAt b (i + 5) == c5

/-- The 7 bytes from `i` on are `c0` … `c6`. -/
@[inline]
def lit7 (b : @& ByteArray) (i : USize) (c0 c1 c2 c3 c4 c5 c6 : UInt8) : Bool :=
  byteAt b i == c0 && byteAt b (i + 1) == c1 && byteAt b (i + 2) == c2 && byteAt b (i + 3) == c3
    && byteAt b (i + 4) == c4 && byteAt b (i + 5) == c5 && byteAt b (i + 6) == c6

/-- The 8 bytes from `i` on are `c0` … `c7`. -/
@[inline]
def lit8 (b : @& ByteArray) (i : USize) (c0 c1 c2 c3 c4 c5 c6 c7 : UInt8) : Bool :=
  byteAt b i == c0 && byteAt b (i + 1) == c1 && byteAt b (i + 2) == c2 && byteAt b (i + 3) == c3
    && byteAt b (i + 4) == c4 && byteAt b (i + 5) == c5 && byteAt b (i + 6) == c6
    && byteAt b (i + 7) == c7

/-- The 9 bytes from `i` on are `c0` … `c8`. -/
@[inline]
def lit9 (b : @& ByteArray) (i : USize) (c0 c1 c2 c3 c4 c5 c6 c7 c8 : UInt8) : Bool :=
  byteAt b i == c0 && byteAt b (i + 1) == c1 && byteAt b (i + 2) == c2 && byteAt b (i + 3) == c3
    && byteAt b (i + 4) == c4 && byteAt b (i + 5) == c5 && byteAt b (i + 6) == c6
    && byteAt b (i + 7) == c7 && byteAt b (i + 8) == c8

/-- The 10 bytes from `i` on are `c0` … `c9`. -/
@[inline]
def lit10 (b : @& ByteArray) (i : USize) (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : UInt8) : Bool :=
  byteAt b i == c0 && byteAt b (i + 1) == c1 && byteAt b (i + 2) == c2 && byteAt b (i + 3) == c3
    && byteAt b (i + 4) == c4 && byteAt b (i + 5) == c5 && byteAt b (i + 6) == c6
    && byteAt b (i + 7) == c7 && byteAt b (i + 8) == c8 && byteAt b (i + 9) == c9

/-- Classify the key whose opening quote is at `i` and whose length
is `kl` bytes: a switch on the first byte, then on the length — which
leaves at most four candidates — and an unrolled `litN` compare of
the rest.  A key outside the format is `kUnknown`, which every slot
loop rejects. -/
make_key_at_function keyAt

/--
The position of a key's value, given the key's closing quote at
`ke`: past the colon, whitespace skipped on both sides.  `i` when the
colon is missing, which every caller rejects.
-/
def valueAt (b : @& ByteArray) (i ke : USize) : USize :=
  let p := skipWs b (ke + 1)
  if byteAt b p == 58 then skipWs b (p + 1) else i

/-!
## Scalars

Every scanner below takes the position of its value and returns the
value with the position after it.  The primitive digit scanners
(`skipDigits`, `readNat`) return positions and values separately, so
reading a `Nat` — the overwhelmingly common value — allocates
nothing at all.
-/

/-- `true` or `false`. -/
def scanBool (b : @& ByteArray) (i : USize) : ScanRes Bool :=
  if matchLit b i "true".toUTF8 0 then
    .ok true (i + 4)
  else if matchLit b i "false".toUTF8 0 then
    .ok false (i + 5)
  else
    .err ⟨i.toNat, .expectedBool⟩

/--
The value of the decimal digit run `[i, e)` in a machine word.
The caller checks the run is at most 18 digits, which cannot
overflow — every stream index and every `numParams` is far below
that, and the rare long `natVal` literal takes `readNat`.
-/
def readNat64 (b : @& ByteArray) (i e : USize) (acc : UInt64) : UInt64 :=
  if h : i < b.usize then
    if i < e then
      readNat64 b (i + 1) e (acc * 10 + (b.uget i (usizeInBounds b i h) - 48).toUInt64)
    else
      acc
  else
    acc
termination_by b.size - i.toNat
decreasing_by have := usizeInBounds b i h; have := usizeStep b i h; omega

/--
The position after a JSON `int` at `i` — a digit run, `0` alone
or not starting with `0` — or `i` when there is none.  The run is taken
whole, so a digit after a leading `0` makes it no `int` at all.  (The
rule is not pedantry — without it `06` would read as `6`, which is a
record the toolchain's own reader refuses.)
-/
def intEnd (b : @& ByteArray) (i : USize) : USize :=
  let e := skipDigits b i
  if e == i then
    i
  else if byteAt b i == 48 && e != i + 1 then
    i
  else
    e

/--
The position after a JSON number at `i` (an optional minus and an
`int`; the format has no fractions and no exponents), or `i` when there
is none.
-/
def numberEnd (b : @& ByteArray) (i : USize) : USize :=
  if byteAt b i == 45 then
    let e := intEnd b (i + 1)
    if e == i + 1 then i else e
  else
    intEnd b i

/--
The position after a JSON number at `i` that denotes a natural
number, or `i` when there is none: a number with no minus, or `-0`.  A
`natVal` literal is a quoted decimal STRING and not a JSON number, so
it does not come through here.
-/
def numEnd (b : @& ByteArray) (i : USize) : USize :=
  if byteAt b i == 45 then
    if byteAt b (i + 1) == 48 && ! isDigit (byteAt b (i + 2)) then i + 2 else i
  else
    intEnd b i

/--
The value of the number `[i, e)` that `numEnd` delimited: `0` for
`-0`, otherwise the digit run's, in a machine word while the run is
short enough for one, by `Nat` accumulation (which overflows into GMP
by itself) for a long literal.
-/
def readNatAt (b : @& ByteArray) (i e : USize) : Nat :=
  if e - i ≤ 18 then
    -- `-0` is the one number of two bytes that is not a digit run
    if e - i == 2 && byteAt b i == 45 then 0 else (readNat64 b i e 0).toNat
  else
    readNat b i 0

/-- Does the string body `[j, e)` contain a backslash? -/
def hasEscape (b : @& ByteArray) (j e : USize) : Bool :=
  if h : j < b.usize then
    if j < e then
      if b.uget j (usizeInBounds b j h) == 92 then true else hasEscape b (j + 1) e
    else
      false
  else
    false
termination_by b.size - j.toNat
decreasing_by have := usizeInBounds b j h; have := usizeStep b j h; omega

/--
The value of a hexadecimal digit (shared with the specification:
a character class, like `isDigit`).
-/
def hexVal (c : UInt8) : Option Nat :=
  if 48 ≤ c && c ≤ 57 then
    some (c.toNat - 48)
  else if 97 ≤ c && c ≤ 102 then
    some (c.toNat - 87)
  else if 65 ≤ c && c ≤ 70 then
    some (c.toNat - 55)
  else
    none

/--
The code point a short escape `\c` stands for (RFC 8259 §7), shared
with the specification as `hexVal` is.
-/
def escChar (c : UInt8) : Option Nat :=
  if c == 34 then
    some 34
  else if c == 92 then
    some 92
  else if c == 47 then
    some 47
  else if c == 98 then
    some 8
  else if c == 102 then
    some 12
  else if c == 110 then
    some 10
  else if c == 114 then
    some 13
  else if c == 116 then
    some 9
  else
    none

/-- The value of the four hexadecimal digits at `j`. -/
def hex4 (b : @& ByteArray) (j : USize) : Option Nat := do
  let a ← hexVal (byteAt b j)
  let c ← hexVal (byteAt b (j + 1))
  let d ← hexVal (byteAt b (j + 1 + 1))
  let e ← hexVal (byteAt b (j + 1 + 1 + 1))
  some (((a * 16 + c) * 16 + d) * 16 + e)

/--
Where the run of raw bytes at `j` ends: the next backslash, or the
end of the array.
-/
def runEnd (b : @& ByteArray) (j : USize) : USize :=
  if h : j < b.usize then
    if b.uget j (usizeInBounds b j h) == 92 then j else runEnd b (j + 1)
  else
    j
termination_by b.size - j.toNat
decreasing_by have := usizeInBounds b j h; have := usizeStep b j h; omega

/--
Decode the string body `b` from `j` onto `acc` (RFC 8259 §7): a
raw run is validated as UTF-8 when the walk reaches it, an escape adds
its character, and a surrogate escape must be the first half of a pair
whose second half follows.  The no-escape body never comes here
(`scanString` slices it instead), so this is the rare path.
-/
def unescapeGo (b : @& ByteArray) (j : USize) (acc : String) : Except ErrTag String :=
  if h : j < b.usize then
    if b.uget j (usizeInBounds b j h) == 92 then
      let d := byteAt b (j + 1)
      if d == 117 then
        match hex4 b (j + 1 + 1) with
        | none => .error .badEscape
        | some u =>
          let j6 := j + 1 + 1 + 1 + 1 + 1 + 1
          if u < 0xD800 || 0xE000 ≤ u then
            if _hj : j < j6 then
              unescapeGo b j6 (acc.push (Char.ofNat u))
            else
              .error .noProgress
          else if 0xDC00 ≤ u then
            .error .badSurrogate
          else if byteAt b j6 == 92 && byteAt b (j6 + 1) == 117 then
            match hex4 b (j6 + 1 + 1) with
            | none => .error .badEscape
            | some u2 =>
              if 0xDC00 ≤ u2 && u2 < 0xE000 then
                let j12 := j6 + 1 + 1 + 1 + 1 + 1 + 1
                if _hj : j < j12 then
                  unescapeGo b j12
                    (acc.push (Char.ofNat (0x10000 + (u - 0xD800) * 0x400 + (u2 - 0xDC00))))
                else
                  .error .noProgress
              else
                .error .badSurrogate
          else
            .error .badSurrogate
      else
        match escChar d with
        | some v =>
          if _hj : j < j + 1 + 1 then
            unescapeGo b (j + 1 + 1) (acc.push (Char.ofNat v))
          else
            .error .noProgress
        | none => .error .badEscape
    else
      let k := runEnd b (j + 1)
      match String.fromUTF8? (b.extract j.toNat k.toNat) with
      | none => .error .badUtf8
      | some s => if _hj : j < k then unescapeGo b k (acc ++ s) else .error .noProgress
  else
    .ok acc
termination_by b.size - j.toNat
decreasing_by
  all_goals
    have := usizeInBounds b j h
    first | exact Nat.sub_lt_sub_left (by omega) (USize.lt_iff_toNat_lt.mp _hj)

/--
A JSON string at `i`: the no-escape body is sliced out of the
chunk and validated by `String.fromUTF8?`; a backslash diverts to
`unescapeGo`.
-/
def scanString (b : @& ByteArray) (i : USize) : ScanRes String :=
  if byteAt b i != 34 then
    .err ⟨i.toNat, .expectedString⟩
  else
    let e := strClose b (i + 1)
    if e == 0 then
      .err ⟨i.toNat, .expectedString⟩
    else if hasEscape b (i + 1) e then
      -- the decoder is handed the body, sliced out: its `\u` lookahead
      -- then reads nothing outside the string
      let body := b.extract (i + 1).toNat e.toNat
      match unescapeGo body 0 "" with
      | .ok s => .ok s (e + 1)
      | .error t => .err ⟨i.toNat, t⟩
    else
      match String.fromUTF8? (b.extract (i + 1).toNat e.toNat) with
      | some s => .ok s (e + 1)
      | none => .err ⟨i.toNat, .badUtf8⟩

/--
The value of a decimal digit string, `none` when it is empty or
holds anything but digits (the slow path of `scanQuotedNat`).
-/
def decimalValue? (s : String) : Option Nat :=
  if !s.isEmpty && s.all Char.isDigit then
    some (s.foldl (fun n c => 10 * n + (c.toNat - 48)) 0)
  else
    none

/--
A quoted decimal (`"natVal":"12"`): digits between the quotes,
read without decoding; a string with escapes is decoded first.
-/
def scanQuotedNat (b : @& ByteArray) (i : USize) : ScanRes Nat :=
  if byteAt b i != 34 then
    .err ⟨i.toNat, .badNatVal⟩
  else
    let e := skipDigits b (i + 1)
    if e != i + 1 && byteAt b e == 34 then
      .ok (readNatAt b (i + 1) e) (e + 1)
    else
      match scanString b i with
      | .err err => .err err
      | .ok s e =>
        match decimalValue? s with
        | some n => .ok n e
        | none => .err ⟨i.toNat, .badNatVal⟩

/-- The binder info a spelling names. -/
def BinderInfoRec.ofString? : String → Option BinderInfoRec
  | "default" => some .default
  | "implicit" => some .implicit
  | "strictImplicit" => some .strictImplicit
  | "instImplicit" => some .instImplicit
  | _ => none

/--
The four `binderInfo` spellings: compared in place, or decoded
first when written with escapes.
-/
def scanBinderInfo (b : @& ByteArray) (i : USize) : ScanRes BinderInfoRec :=
  if byteAt b i != 34 then
    .err ⟨i.toNat, .badBinderInfo⟩
  else if matchLit b (i + 1) "default\"".toUTF8 0 then
    .ok .default (i + 9)
  else if matchLit b (i + 1) "implicit\"".toUTF8 0 then
    .ok .implicit (i + 10)
  else if matchLit b (i + 1) "strictImplicit\"".toUTF8 0 then
    .ok .strictImplicit (i + 16)
  else if matchLit b (i + 1) "instImplicit\"".toUTF8 0 then
    .ok .instImplicit (i + 14)
  else
    match scanString b i with
    | .err err => .err err
    | .ok s e =>
      match BinderInfoRec.ofString? s with
      | some bi => .ok bi e
      | none => .err ⟨i.toNat, .badBinderInfo⟩

/--
The key of the member whose key's opening quote is at `i` and
closing quote at `ke`: classified in place (`keyAt`), or — when that
does not know it, which a key written with escapes never is — decoded
and looked up by its spelling.
-/
@[inline]
def keyOfMember (b : @& ByteArray) (i ke : USize) : Key :=
  let k := keyAt b i (ke - (i + 1))
  if k != .kUnknown then
    k
  else
    match unescapeGo (b.extract (i + 1).toNat ke.toNat) 0 "" with
    | .ok s => Key.ofString s
    | .error _ => .kUnknown

/-! ## Lists -/

/--
`[n, …]`, the shape every index list of the format has.
`wantItem` is JSON's own alternation: no empty member, no trailing
comma.
-/
def scanNatListLoop (b : @& ByteArray) (i : USize) (acc : List Nat) (wantItem : Bool)
    : ScanRes (List Nat) :=
  if h : i < b.usize then
    let c := b.uget i (usizeInBounds b i h)
    if isWs c then
      scanNatListLoop b (i + 1) acc wantItem
    else if c == 93 then
      if wantItem && !acc.isEmpty then
        .err ⟨i.toNat, .expectedList⟩
      else
        .ok acc.reverse (i + 1)
    else if c == 44 then
      if wantItem then
        .err ⟨i.toNat, .expectedList⟩
      else
        scanNatListLoop b (i + 1) acc true
    else if isDigit c || c == 45 then
      if !wantItem then
        .err ⟨i.toNat, .expectedList⟩
      else
        let e := numEnd b i
        if e == i then
          .err ⟨i.toNat, .expectedNat⟩
        else if _hj : i < e then
          scanNatListLoop b e (readNatAt b i e :: acc) false
        else
          .err ⟨i.toNat, .noProgress⟩
    else
      .err ⟨i.toNat, .expectedList⟩
  else
    .err ⟨i.toNat, .expectedList⟩
termination_by b.size - i.toNat
decreasing_by
  all_goals
    first
    | (have := usizeInBounds b i h; have := usizeStep b i h; omega)
    | exact Nat.sub_lt_sub_left (usizeInBounds b i h) (USize.lt_iff_toNat_lt.mp _hj)

def scanNatList (b : @& ByteArray) (i : USize) : ScanRes (List Nat) :=
  if byteAt b i == 91 then
    scanNatListLoop b (i + 1) [] true
  else
    .err ⟨i.toNat, .expectedList⟩

/-! ## The variant-valued field -/

/-- The reducibility hint a spelling names. -/
def HintsRec.ofString? : String → Option HintsRec
  | "abbrev" => some .abbrev
  | "opaque" => some .opaque
  | _ => none

/-- A definition's `hints`: `"abbrev"`, `"opaque"` or `{"regular":n}`. -/
def scanHints (b : @& ByteArray) (i : USize) : ScanRes HintsRec :=
  if byteAt b i == 34 then
    if matchLit b (i + 1) "abbrev\"".toUTF8 0 then
      .ok .«abbrev» (i + 8)
    else if matchLit b (i + 1) "opaque\"".toUTF8 0 then
      .ok .«opaque» (i + 8)
    else
      match scanString b i with
      | .err err => .err err
      | .ok s e =>
        match HintsRec.ofString? s with
        | some h => .ok h e
        | none => .err ⟨i.toNat, .badHints⟩
  else if byteAt b i == 123 then
    let p := skipWs b (i + 1)
    if byteAt b p != 34 then
      .err ⟨i.toNat, .badHints⟩
    else
      let ke := keyEnd b (p + 1)
      if ke == 0 then
        .err ⟨p.toNat, .badHints⟩
      else
        match keyOfMember b p ke with
        | .kRegular =>
          let v := valueAt b p ke
          if v == p then
            .err ⟨p.toNat, .expectedColon⟩
          else
            let e := numEnd b v
            if e == v then
              .err ⟨v.toNat, .expectedNat⟩
            else
              let q := skipWs b e
              if byteAt b q == 125 then
                .ok (.regular (readNatAt b v e)) (q + 1)
              else
                .err ⟨q.toNat, .expectedComma⟩
        | _ => .err ⟨p.toNat, .badHints⟩
  else
    .err ⟨i.toNat, .badHints⟩

/-!
## Skipped values

The value of the `meta` header and the data of an `mdata` expression are
checked to be JSON values — strings strictly, as everywhere, integers only,
arrays and objects balanced, all inside the line — and skipped: nothing in
them is read.  The skippers follow JSON's grammar one
production each and return the position after what they read, `0` when
it is not there.
-/

/--
A skipper's step to a later position `x`, past one inside the array:
the measure's first component drops.
-/
theorem skip_dec {b : ByteArray} {i x : USize} {r₁ r₂ : Nat} (h : i < x ∧ i < b.usize)
    : Prod.Lex (· < ·) (· < ·) (b.size - x.toNat, r₁) (b.size - i.toNat, r₂) := by
  apply Prod.Lex.left
  have h1 := USize.lt_iff_toNat_lt.mp h.1
  have h2 := usizeInBounds b i h.2
  omega

mutual

/-- Skip a JSON value at `i`. -/
def skipValue (b : @& ByteArray) (i : USize) : USize :=
  if h : i < b.usize then
    let c := b.uget i (usizeInBounds b i h)
    if c == 34 then
      match scanString b i with
      | .ok _ e => e
      | .err _ => 0
    else if c == 91 then
      skipArrayRest b (i + 1)
    else if c == 123 then
      skipObjectRest b (i + 1)
    else if c == 110 then
      if matchLit b (i + 1) "ull".toUTF8 0 then i + 4 else 0
    else if c == 116 then
      if matchLit b (i + 1) "rue".toUTF8 0 then i + 4 else 0
    else if c == 102 then
      if matchLit b (i + 1) "alse".toUTF8 0 then i + 5 else 0
    else
      let e := numberEnd b i
      if e == i then 0 else e
  else
    0
termination_by (b.size - i.toNat, 2)
decreasing_by
  all_goals
    have := usizeInBounds b i h
    have := usizeStep b i h
    apply Prod.Lex.left
    omega

/-- Skip the rest of an array whose `[` is before `i`. -/
def skipArrayRest (b : @& ByteArray) (i : USize) : USize :=
  let j := skipWs b i
  if byteAt b j == 93 then
    j + 1
  else if _h : i ≤ j then
    skipElements b j
  else
    0
termination_by (b.size - i.toNat, 4)
decreasing_by
  exact Prod.Lex.right' _ (Nat.sub_le_sub_left (USize.le_iff_toNat_le.mp _h) _) (by omega)

/-- Skip an array's elements and its `]`, from the first element. -/
def skipElements (b : @& ByteArray) (i : USize) : USize :=
  let e := skipValue b i
  if e == 0 then
    0
  else if _h : i < e ∧ i < b.usize then
    skipAfterElement b e
  else
    0
termination_by (b.size - i.toNat, 3)
decreasing_by
  · exact Prod.Lex.right' _ (Nat.le_refl _) (by omega)
  · exact skip_dec _h

/--
Skip what follows an array element: `,` and the next element, or
`]`.
-/
def skipAfterElement (b : @& ByteArray) (i : USize) : USize :=
  let j := skipWs b i
  if byteAt b j == 44 then
    let k := skipWs b (j + 1)
    if _h : i < k ∧ i < b.usize then skipElements b k else 0
  else if byteAt b j == 93 then
    j + 1
  else
    0
termination_by (b.size - i.toNat, 0)
decreasing_by exact skip_dec _h

/-- Skip the rest of an object whose `{` is before `i`. -/
def skipObjectRest (b : @& ByteArray) (i : USize) : USize :=
  let j := skipWs b i
  if byteAt b j == 125 then
    j + 1
  else if _h : i ≤ j then
    skipMembers b j
  else
    0
termination_by (b.size - i.toNat, 4)
decreasing_by
  exact Prod.Lex.right' _ (Nat.sub_le_sub_left (USize.le_iff_toNat_le.mp _h) _) (by omega)

/-- Skip an object's members and its `}`, from the first key. -/
def skipMembers (b : @& ByteArray) (i : USize) : USize :=
  if byteAt b i != 34 then
    0
  else
    match scanString b i with
    | .err _ => 0
    | .ok _ e =>
      let j := skipWs b e
      if byteAt b j != 58 then
        0
      else
        let k := skipWs b (j + 1)
        if _h₁ : i < k ∧ i < b.usize then
          let e₂ := skipValue b k
          if e₂ == 0 then
            0
          else if _h : i < e₂ ∧ i < b.usize then
            skipAfterMember b e₂
          else
            0
        else
          0
termination_by (b.size - i.toNat, 3)
decreasing_by
  · exact skip_dec _h₁
  · exact skip_dec _h

/--
Skip what follows an object member: `,` and the next member, or
`}`.
-/
def skipAfterMember (b : @& ByteArray) (i : USize) : USize :=
  let j := skipWs b i
  if byteAt b j == 44 then
    let k := skipWs b (j + 1)
    if _h : i < k ∧ i < b.usize then skipMembers b k else 0
  else if byteAt b j == 125 then
    j + 1
  else
    0
termination_by (b.size - i.toNat, 0)
decreasing_by exact skip_dec _h

@[specialize]
def scanListOfLoop
    (b : @& ByteArray) (i : USize) (acc : List α) (wantItem : Bool)
    (f : ByteArray → USize → ScanRes α)
    : ScanRes (List α) :=
  if h : i < b.usize then
    let c := b.uget i (usizeInBounds b i h)
    if isWs c then
      scanListOfLoop b (i + 1) acc wantItem f
    else if c == 93 then
      if wantItem && !acc.isEmpty then
        .err ⟨i.toNat, .expectedList⟩
      else
        .ok acc.reverse (i + 1)
    else if c == 44 then
      if wantItem then
        .err ⟨i.toNat, .expectedList⟩
      else
        scanListOfLoop b (i + 1) acc true f
    else if c == 123 then
      if !wantItem then
        .err ⟨i.toNat, .expectedList⟩
      else
        match f b i with
        | .err err => .err err
        | .ok x e =>
          if _hj : i < e then
            scanListOfLoop b e (x :: acc) false f
          else
            .err ⟨i.toNat, .noProgress⟩
    else
      .err ⟨i.toNat, .expectedList⟩
  else
    .err ⟨i.toNat, .expectedList⟩
termination_by b.size - i.toNat
decreasing_by
  all_goals
    first
    | (have := usizeInBounds b i h; have := usizeStep b i h; omega)
    | exact Nat.sub_lt_sub_left (usizeInBounds b i h) (USize.lt_iff_toNat_lt.mp _hj)

@[inline]
def scanListOf (b : @& ByteArray) (i : USize) (f : ByteArray → USize → ScanRes α)
    : ScanRes (List α) :=
  if byteAt b i == 91 then
    scanListOfLoop b (i + 1) [] true f
  else
    .err ⟨i.toNat, .expectedList⟩

end

/-!
## The objects

Every object of the format is read by the same **slot loop**: a
key is classified, its value is scanned into a slot, and a bit is set
in `seen`.  Key order is therefore irrelevant, a duplicate key is an
error, a key outside the object kind is an error, and the closing brace
checks that every key the record kind requires has been seen.
`wantMember` is JSON's own alternation: no empty member, no trailing
comma.
-/

/-- `{"pre":p,"str":s}` — a name-table entry's string payload. -/
declare_json_parser scanStrName : NameRec
  | {"pre" : pre : Nat, "str" : s : String} => .str pre s

/-- `{"i":n,"pre":p}` — a name-table entry's numeric payload. -/
declare_json_parser scanNumName : NameRec
  | {"i" : n : Nat, "pre" : pre : Nat} => .num pre n

/-- `{"arg":A,"fn":F}` — 80 % of every stream's lines. -/
declare_json_parser scanAppExpr : ExprRec
  | {"arg" : arg : Nat, "fn" : fn : Nat} => .app fn arg

/-- A `lam` binder. -/
declare_json_parser scanLamExpr : ExprRec
  | {"binderInfo" : bi : BinderInfoRec # scanBinderInfo, "body" : bd : Nat, "name" : nm : Nat, "type" : ty : Nat} =>
    .lam nm bi ty bd

/-- A `forallE` binder. -/
declare_json_parser scanForallExpr : ExprRec
  | {"binderInfo" : bi : BinderInfoRec # scanBinderInfo, "body" : bd : Nat, "name" : nm : Nat, "type" : ty : Nat} =>
    .forallE nm bi ty bd

/-- A `letE` binder. -/
declare_json_parser scanLetExpr : ExprRec
  | {"body" : bd : Nat, "name" : nm : Nat, "nondep" : nd : Bool, "type" : ty : Nat, "value" : vl : Nat} =>
    .letE nm ty vl bd nd

/-- `{"name":N,"us":[…]}`. -/
declare_json_parser scanConstExpr : ExprRec
  | {"name" : nm : Nat, "us" : us : List Nat # scanNatList} =>
    .const nm us

/-- `{"idx":i,"struct":S,"typeName":T}`. -/
declare_json_parser scanProjExpr : ExprRec
  | {"idx" : ix : Nat, "struct" : st : Nat, "typeName" : tn : Nat} =>
    .proj tn ix st

/--
`{"data":{…},"expr":e}` — an expression annotation.  The data object is
checked to be JSON and skipped.
-/
declare_json_parser scanMdataExpr : ExprRec
  | {"data" : _x : Unit, "expr" : ex : Nat} => .mdata ex

/-- One recursor rule of an inductive record. -/
declare_json_parser scanRule : RuleRec
  | {"ctor" : ctor : Nat, "nfields" : nfields : Nat, "rhs" : rhs : Nat} =>
      { ctor, nfields, rhs }

/-- The `[…]` of Rule records. -/
def scanRules (b : @& ByteArray) (i : USize) : ScanRes (List RuleRec) := scanListOf b i scanRule

/-- One member of an inductive record's `recs`. -/
declare_json_parser scanIndRec : IndRecRec
  | {"isUnsafe" : isUns : Bool, "k" : kf : Bool, "levelParams" : lps : List Nat # scanNatList,
      "name" : nm : Nat, "numIndices" : nIdx : Nat, "numMinors" : nMin : Nat,
      "numMotives" : nMot : Nat, "numParams" : nP : Nat,
      "rules" : rules : List RuleRec # scanRules, "type" : ty : Nat,
      "all" : al : List Nat # scanNatList} =>
    ⟨⟨nm, lps, ty⟩, isUns, kf, nIdx, nMin, nMot, nP, rules, al⟩

/-- The `[…]` of IndRec records. -/
def scanIndRecs (b : @& ByteArray) (i : USize) : ScanRes (List IndRecRec) :=
  scanListOf b i scanIndRec

/-- One member of an inductive record's `types`. -/
declare_json_parser scanIndType : IndTypeRec
  | {"ctors" : ctors : List Nat # scanNatList,
      "isRec" : isRec : Bool, "isReflexive" : isRefl : Bool, "isUnsafe" : isUns : Bool,
      "levelParams" : lps : List Nat # scanNatList, "name" : nm : Nat,
      "numIndices" : nIdx : Nat, "numNested" : nNest : Nat, "numParams" : nP : Nat,
      "type" : ty : Nat, "all" : al : List Nat # scanNatList} =>
    ⟨⟨nm, lps, ty⟩, ctors, isRec, isRefl, isUns, nIdx, nNest, nP, al⟩

/-- The `[…]` of IndType records. -/
def scanIndTypes (b : @& ByteArray) (i : USize) : ScanRes (List IndTypeRec) :=
  scanListOf b i scanIndType

/-- One member of an inductive record's `ctors`. -/
declare_json_parser scanIndCtor : IndCtorRec
  | {"isUnsafe" : isUns : Bool, "levelParams" : lps : List Nat # scanNatList, "name" : nm : Nat,
      "numFields" : nF : Nat, "numParams" : nP : Nat, "type" : ty : Nat, "cidx" : ci : Nat,
      "induct" : ind : Nat} =>
    ⟨⟨nm, lps, ty⟩, isUns, nF, nP, ci, ind⟩

/-- The `[…]` of IndCtor records. -/
def scanIndCtors (b : @& ByteArray) (i : USize) : ScanRes (List IndCtorRec) :=
  scanListOf b i scanIndCtor

/-- An `axiom` record. -/
declare_json_parser scanAxiomDecl : DeclRec
  | {"isUnsafe" : isUns : Bool, "levelParams" : lps : List Nat # scanNatList, "name" : nm : Nat,
      "type" : ty : Nat} =>
    .ax ⟨nm, lps, ty⟩ isUns

/-- A `def` record. -/
declare_json_parser scanDefDecl : DeclRec
  | {"all" : al : List Nat # scanNatList, "hints" : hints : HintsRec # scanHints,
      "levelParams" : lps : List Nat # scanNatList, "name" : nm : Nat, "safety" : safety : String,
      "type" : ty : Nat, "value" : vl : Nat} =>
    .defn ⟨nm, lps, ty⟩ vl hints safety al

/-- A `thm` record. -/
declare_json_parser scanThmDecl : DeclRec
  | {"all" : al : List Nat # scanNatList, "levelParams" : lps : List Nat # scanNatList,
      "name" : nm : Nat, "type" : ty : Nat, "value" : vl : Nat} =>
    .thm ⟨nm, lps, ty⟩ vl al

/-- An `opaque` record. -/
declare_json_parser scanOpaqueDecl : DeclRec
  | {"all" : al : List Nat # scanNatList, "isUnsafe" : isUns : Bool := false,
      "levelParams" : lps : List Nat # scanNatList, "name" : nm : Nat,
      "type" : ty : Nat, "value" : vl : Nat} =>
    .opaq ⟨nm, lps, ty⟩ vl isUns al

/-- A `quot` record. -/
declare_json_parser scanQuotDecl : DeclRec
  | {"kind" : kind : String, "levelParams" : lps : List Nat # scanNatList,
      "name" : nm : Nat, "type" : ty : Nat} =>
    .quot ⟨nm, lps, ty⟩ kind

/-- An `inductive` record: three arrays of member records. -/
declare_json_parser scanIndDecl : DeclRec
  | {"ctors" : ctors : List IndCtorRec # scanIndCtors,
      "recs" : recs : List IndRecRec # scanIndRecs,
      "types" : types : List IndTypeRec # scanIndTypes} =>
    .ind types ctors recs

/-!
## The line

A line carries at most one index key (`in`/`il`/`ie`) and exactly one
payload key.  The payload keys of the three table kinds are disjoint,
so the payload is read before it is known which table it belongs to
and the two are matched at the closing brace — which is what makes
the scanner indifferent to key order even though the raw stream
sorts its keys and writes the payload first
(`{"app":{"arg":1,"fn":7},"ie":8}`).
-/

/-- A line's payload, before it is matched with its index key. -/
inductive LinePayload where
  | absent
  | name (r : NameRec)
  | level (r : LevelRec)
  | expr (r : ExprRec)
  | decl (d : DeclRec)
  | header

def LinePayload.isAbsent : LinePayload → Bool
  | .absent => true
  | _ => false

/--
The members of one line.  `idxKind` is `0` for none, `1` for
`in`, `2` for `il`, `3` for `ie`.
-/
def scanLineLoop
    (b : @& ByteArray) (i : USize) (wantMember : Bool) (idxKind : UInt8) (idx : Nat)
    (pl : LinePayload)
    : ScanRes LineRec :=
  if h : i < b.usize then
    let c := b.uget i (usizeInBounds b i h)
    if isWs c then
      scanLineLoop b (i + 1) wantMember idxKind idx pl
    else if c == 125 then
      if wantMember && (idxKind != 0 || !pl.isAbsent) then
        .err ⟨i.toNat, .expectedKey⟩
      else
        match pl, idxKind with
        | .name r, 1 => .ok (.name idx r) (i + 1)
        | .level r, 2 => .ok (.level idx r) (i + 1)
        | .expr r, 3 => .ok (.expr idx r) (i + 1)
        | .decl d, 0 => .ok (.decl d) (i + 1)
        | .header, 0 => .ok .header (i + 1)
        | .absent, _ => .err ⟨i.toNat, .missingKey⟩
        | _, _ => .err ⟨i.toNat, .mixedKeys⟩
    else if c == 44 then
      if wantMember then
        .err ⟨i.toNat, .expectedKey⟩
      else
        scanLineLoop b (i + 1) true idxKind idx pl
    else if c == 34 then
      if !wantMember then
        .err ⟨i.toNat, .expectedComma⟩
      else
        let ke := keyEnd b (i + 1)
        let v := valueAt b i ke
        if ke == 0 then
          .err ⟨i.toNat, .expectedKey⟩
        else if v == i then
          .err ⟨i.toNat, .expectedColon⟩
        else
          let k := keyOfMember b i ke
          match k with
          | .kIn | .kIl | .kIe =>
            if idxKind != 0 then
              .err ⟨i.toNat, .duplicateKey⟩
            else
              let e := numEnd b v
              if e == v then
                .err ⟨v.toNat, .expectedNat⟩
              else if _hj : i < e then
                scanLineLoop b e false
                  (match k with
                    | .kIn => 1
                    | .kIl => 2
                    | _ => 3)
                  (readNatAt b v e) pl
              else
                .err ⟨i.toNat, .noProgress⟩
          | .kBvar | .kSort | .kSucc | .kParam =>
            if !pl.isAbsent then
              .err ⟨i.toNat, .duplicateKey⟩
            else
              let e := numEnd b v
              if e == v then
                .err ⟨v.toNat, .expectedNat⟩
              else if _hj : i < e then
                let n := readNatAt b v e
                scanLineLoop b e false idxKind idx
                  (match k with
                    | .kBvar => .expr (.bvar n)
                    | .kSort => .expr (.sort n)
                    | .kSucc => .level (.succ n)
                    | _ => .level (.param n))
              else
                .err ⟨i.toNat, .noProgress⟩
          | .kMax | .kImax =>
            if !pl.isAbsent then
              .err ⟨i.toNat, .duplicateKey⟩
            else
              match scanNatList b v with
              | .err err => .err err
              | .ok us e =>
                match us with
                | [a, d] =>
                  if _hj : i < e then
                    scanLineLoop b e false idxKind idx
                      (match k with
                        | .kMax => .level (.max a d)
                        | _ => .level (.imax a d))
                  else
                    .err ⟨i.toNat, .noProgress⟩
                | _ => .err ⟨v.toNat, .expectedList⟩
          | .kStr | .kNum =>
            if !pl.isAbsent then
              .err ⟨i.toNat, .duplicateKey⟩
            else
              match (match k with
                | .kStr => scanStrName b v
                | _ => scanNumName b v) with
              | .err err => .err err
              | .ok r e =>
                if _hj : i < e then
                  scanLineLoop b e false idxKind idx (.name r)
                else
                  .err ⟨i.toNat, .noProgress⟩
          | .kApp | .kLam | .kForallE | .kLetE | .kConst | .kProj | .kMdata =>
            if !pl.isAbsent then
              .err ⟨i.toNat, .duplicateKey⟩
            else
              match (match k with
                | .kApp => scanAppExpr b v
                | .kLam => scanLamExpr b v
                | .kForallE => scanForallExpr b v
                | .kLetE => scanLetExpr b v
                | .kConst => scanConstExpr b v
                | .kProj => scanProjExpr b v
                | _ => scanMdataExpr b v) with
              | .err err => .err err
              | .ok r e =>
                if _hj : i < e then
                  scanLineLoop b e false idxKind idx (.expr r)
                else
                  .err ⟨i.toNat, .noProgress⟩
          | .kNatVal =>
            if !pl.isAbsent then
              .err ⟨i.toNat, .duplicateKey⟩
            else
              match scanQuotedNat b v with
              | .err err => .err err
              | .ok n e =>
                if _hj : i < e then
                  scanLineLoop b e false idxKind idx (.expr (.natVal n))
                else
                  .err ⟨i.toNat, .noProgress⟩
          | .kStrVal =>
            if !pl.isAbsent then
              .err ⟨i.toNat, .duplicateKey⟩
            else
              match scanString b v with
              | .err err => .err err
              | .ok str e =>
                if _hj : i < e then
                  scanLineLoop b e false idxKind idx (.expr (.strVal str))
                else
                  .err ⟨i.toNat, .noProgress⟩
          | .kAxiom | .kDef | .kThm | .kOpaque | .kQuot | .kInductive =>
            if !pl.isAbsent then
              .err ⟨i.toNat, .duplicateKey⟩
            else
              match (match k with
                | .kAxiom => scanAxiomDecl b v
                | .kDef => scanDefDecl b v
                | .kThm => scanThmDecl b v
                | .kOpaque => scanOpaqueDecl b v
                | .kQuot => scanQuotDecl b v
                | _ => scanIndDecl b v) with
              | .err err => .err err
              | .ok d e =>
                if _hj : i < e then
                  scanLineLoop b e false idxKind idx (.decl d)
                else
                  .err ⟨i.toNat, .noProgress⟩
          | .kMeta =>
            if !pl.isAbsent then
              .err ⟨i.toNat, .duplicateKey⟩
            else if byteAt b v != 123 then
              .err ⟨v.toNat, .expectedObject⟩
            else
              let e := skipValue b v
              if e == 0 then
                .err ⟨v.toNat, .expectedObject⟩
              else if _hj : i < e then
                scanLineLoop b e false idxKind idx .header
              else
                .err ⟨i.toNat, .noProgress⟩
          | _ => .err ⟨i.toNat, .unknownKey⟩
    else
      .err ⟨i.toNat, .expectedComma⟩
  else
    .err ⟨i.toNat, .expectedComma⟩
termination_by b.size - i.toNat
decreasing_by
  all_goals
    first
    | (have := usizeInBounds b i h; have := usizeStep b i h; omega)
    | exact Nat.sub_lt_sub_left (usizeInBounds b i h) (USize.lt_iff_toNat_lt.mp _hj)

/--
One line of the stream from `i`: the record, and **the position
after its newline** — or `0` when the buffer ran out before a newline
did, which tells the driver that these bytes are an incomplete tail to
carry into the next chunk rather than a line (a continue position is
never `0`: it is at least one past the newline).  Anything between the
record's closing brace and the newline other than whitespace is an
error, and so is a line that is not a record (a blank one included).

Reading the line and finding its end are therefore ONE pass: the
record scanner stops at the closing brace and only the handful of
bytes after it are looked at again.
-/
def scanLineFwd (b : @& ByteArray) (i : USize) : ScanRes LineRec :=
  let s := skipWs b i
  if byteAt b s != '{'.toUInt8 then
    .err ⟨s.toNat, .expectedObject⟩
  else
    match scanLineLoop b (s + 1) true 0 0 .absent with
    | .err e => .err e
    | .ok r j =>
      let p := skipWs b j
      if byteAt b p == '\n'.toUInt8 then
        .ok r (p + 1)
      else if b.usize ≤ p then
        .ok r 0
      else
        .err ⟨p.toNat, .trailing⟩

/--
Is there a newline at or after `i`?  Asked only when a line failed
to scan, to tell a malformed record from one a chunk boundary cut in
half.
-/
def newlineFrom (b : @& ByteArray) (i : USize) : Bool :=
  if h : i < b.usize then
    b.uget i (usizeInBounds b i h) == '\n'.toUInt8 || newlineFrom b (i + 1)
  else
    false
termination_by b.size - i.toNat
decreasing_by have := usizeInBounds b i h; have := usizeStep b i h; omega

end LeanExport.Scan
