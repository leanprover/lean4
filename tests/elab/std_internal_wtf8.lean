import Std.Internal.Wtf8

/-!
Tests for `Std.Internal.Wtf8.isWellFormed`: fixed cases for UTF-8, unpaired surrogates, paired
surrogates, overlong and out-of-range encodings, stray and truncated sequences, plus a differential
check against a reference generalized-UTF-8 decoder, exhaustive over short strings on a small
alphabet and sampled over longer ones.
-/

open Std.Internal

private def wf (l : List UInt8) : Bool := Wtf8.isWellFormed ⟨l.toArray⟩

-- ---------------------------------------------------------------------------
-- Section: fixed cases
-- ---------------------------------------------------------------------------

section Fixed

-- Empty, ASCII, and ordinary UTF-8 of every length.
#guard wf []
#guard wf [0x00]
#guard wf [0x41, 0x42, 0x7F]
#guard wf "héllo".toUTF8.toList
#guard wf [0xC2, 0x80]              -- U+0080
#guard wf [0xDF, 0xBF]              -- U+07FF
#guard wf [0xE0, 0xA0, 0x80]        -- U+0800
#guard wf [0xE2, 0x82, 0xAC]        -- U+20AC
#guard wf [0xEF, 0xBF, 0xBF]        -- U+FFFF
#guard wf [0xF0, 0x90, 0x80, 0x80]  -- U+10000
#guard wf [0xF0, 0x9F, 0x98, 0x80]  -- U+1F600
#guard wf [0xF4, 0x8F, 0xBF, 0xBF]  -- U+10FFFF
#guard wf "a€😀ü".toUTF8.toList

-- A lone lead surrogate, at the start, middle and end.
#guard wf [0xED, 0xA0, 0x80]
#guard wf [0xED, 0xA0, 0x80, 0x41]
#guard wf [0x41, 0xED, 0xA0, 0x80, 0x42]
#guard wf [0x41, 0xED, 0xA0, 0x80]
#guard wf [0xED, 0xAF, 0xBF]        -- U+DBFF

-- A lone trail surrogate, at the start, middle and end.
#guard wf [0xED, 0xB0, 0x80]
#guard wf [0xED, 0xB0, 0x80, 0x41]
#guard wf [0x41, 0xED, 0xB0, 0x80, 0x42]
#guard wf [0x41, 0xED, 0xB0, 0x80]
#guard wf [0xED, 0xBF, 0xBF]        -- U+DFFF

-- A lead directly followed by a trail is a pair, which WTF-8 spells as one four-byte sequence.
#guard !wf [0xED, 0xA0, 0x80, 0xED, 0xB0, 0x80]
#guard !wf [0xED, 0xAF, 0xBF, 0xED, 0xBF, 0xBF]
#guard !wf [0x41, 0xED, 0xA0, 0x80, 0xED, 0xB0, 0x80, 0x42]
#guard !wf [0xED, 0xA0, 0x80, 0xED, 0xA0, 0x80, 0xED, 0xB0, 0x80]

-- Every other combination of surrogates is unpaired and accepted.
#guard wf [0xED, 0xB0, 0x80, 0xED, 0xA0, 0x80]          -- trail, lead
#guard wf [0xED, 0xA0, 0x80, 0x41, 0xED, 0xB0, 0x80]    -- lead, ASCII, trail
#guard wf [0xED, 0xA0, 0x80, 0xC2, 0x80, 0xED, 0xB0, 0x80]  -- lead, U+0080, trail
#guard wf [0xED, 0xA0, 0x80, 0xED, 0xA0, 0x80]          -- lead, lead
#guard wf [0xED, 0xB0, 0x80, 0xED, 0xB0, 0x80]          -- trail, trail

-- Overlong encodings.
#guard !wf [0xC0, 0x80]
#guard !wf [0xC1, 0xBF]
#guard !wf [0xE0, 0x80, 0x80]
#guard !wf [0xE0, 0x9F, 0xBF]
#guard !wf [0xF0, 0x80, 0x80, 0x80]
#guard !wf [0xF0, 0x8F, 0xBF, 0xBF]

-- Past U+10FFFF.
#guard !wf [0xF4, 0x90, 0x80, 0x80]
#guard !wf [0xF5, 0x80, 0x80, 0x80]
#guard !wf [0xF7, 0xBF, 0xBF, 0xBF]

-- Stray continuation bytes.
#guard !wf [0x80]
#guard !wf [0xBF]
#guard !wf [0x41, 0x80]
#guard !wf [0xC2, 0x80, 0x80]
#guard !wf [0xED, 0xA0, 0x80, 0x80]

-- Truncated sequences.
#guard !wf [0xC2]
#guard !wf [0xE2, 0x82]
#guard !wf [0xED, 0xA0]
#guard !wf [0xED]
#guard !wf [0xF0, 0x9F, 0x98]
#guard !wf [0x41, 0xE2, 0x82]
#guard !wf [0xE2, 0x82, 0x41]
#guard !wf [0xED, 0xA0, 0x41]

-- Bytes that never occur in UTF-8.
#guard !wf [0xFF]
#guard !wf [0xFE]
#guard !wf [0xF8, 0x88, 0x80, 0x80, 0x80]
#guard !wf [0x41, 0xFF, 0x41]

end Fixed

-- ---------------------------------------------------------------------------
-- Section: reference decoder
-- ---------------------------------------------------------------------------

section Reference

private def isCont (b : UInt8) : Bool := b &&& 0xC0 == 0x80

private def contBits (b : UInt8) : Nat := (b &&& 0x3F).toNat

/--
Decodes `l` as generalized UTF-8, where any code point up to `U+10FFFF` (surrogates included) has
its shortest encoding and nothing else is accepted.
-/
private def refDecode : List UInt8 → Option (List Nat)
  | [] => some []
  | a :: rest =>
    if a < 0x80 then
      (a.toNat :: ·) <$> refDecode rest
    else if a &&& 0xE0 == 0xC0 then
      match rest with
      | x :: rest' =>
        let cp := (a &&& 0x1F).toNat * 64 + contBits x
        if isCont x && cp ≥ 0x80 then (cp :: ·) <$> refDecode rest' else none
      | _ => none
    else if a &&& 0xF0 == 0xE0 then
      match rest with
      | x :: y :: rest' =>
        let cp := (a &&& 0x0F).toNat * 4096 + contBits x * 64 + contBits y
        if isCont x && isCont y && cp ≥ 0x800 then (cp :: ·) <$> refDecode rest' else none
      | _ => none
    else if a &&& 0xF8 == 0xF0 then
      match rest with
      | x :: y :: z :: rest' =>
        let cp := (a &&& 0x07).toNat * 262144 + contBits x * 4096 + contBits y * 64 + contBits z
        if isCont x && isCont y && isCont z && cp ≥ 0x10000 && cp ≤ 0x10FFFF then
          (cp :: ·) <$> refDecode rest'
        else
          none
      | _ => none
    else
      none

private def noSurrogatePair : List Nat → Bool
  | a :: b :: r =>
    !(0xD800 ≤ a && a ≤ 0xDBFF && 0xDC00 ≤ b && b ≤ 0xDFFF) && noSurrogatePair (b :: r)
  | _ => true

private def refWellFormed (l : List UInt8) : Bool :=
  match refDecode l with
  | some cps => noSurrogatePair cps
  | none => false

-- The reference agrees with the fixed cases it is checked against below.
#guard refWellFormed [0xED, 0xA0, 0x80, 0x41, 0xED, 0xB0, 0x80]
#guard !refWellFormed [0xED, 0xA0, 0x80, 0xED, 0xB0, 0x80]
#guard !refWellFormed [0xE0, 0x80, 0x80]
#guard !refWellFormed [0xF4, 0x90, 0x80, 0x80]

end Reference

-- ---------------------------------------------------------------------------
-- Section: differential check
-- ---------------------------------------------------------------------------

section Differential

private def alphabet : List UInt8 :=
  [0x41, 0xED, 0xA0, 0xAF, 0xB0, 0xBF, 0x80, 0xC0, 0xC2, 0xE0, 0xF0, 0xF4, 0x90, 0x8F]

/-- Every byte string of length exactly `n` over `alphabet`. -/
private def stringsOfLength : Nat → List (List UInt8)
  | 0 => [[]]
  | n + 1 => (stringsOfLength n).flatMap fun s => alphabet.map (· :: s)

private def disagreements (inputs : List (List UInt8)) : List (List UInt8) :=
  inputs.filter fun l => wf l != refWellFormed l

/-- Exhaustive over `alphabet` up to length 4. -/
private def exhaustive : List (List UInt8) :=
  (List.range 5).flatMap stringsOfLength

/-- info: (41371, []) -/
#guard_msgs in
#eval (exhaustive.length, (disagreements exhaustive).take 5)

private def xorshift (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)

/-- Encodings of code points and surrogates, with a few malformed pieces, to splice together. -/
private def pieces : Array (List UInt8) := #[
  [0x41], [0x7F], [0xC2, 0x80], [0xDF, 0xBF], [0xE2, 0x82, 0xAC], [0xEF, 0xBF, 0xBF],
  [0xF0, 0x9F, 0x98, 0x80], [0xF4, 0x8F, 0xBF, 0xBF],
  [0xED, 0xA0, 0x80], [0xED, 0xAF, 0xBF], [0xED, 0xB0, 0x80], [0xED, 0xBF, 0xBF],
  [0xED, 0xA0, 0x80], [0xED, 0xB0, 0x80],
  [0x80], [0xED, 0xA0], [0xC0, 0x80], [0xE0, 0x80, 0x80], [0xF4, 0x90, 0x80, 0x80], [0xFF]]

/--
`count` pseudo-random strings of 5 to 20 draws each: bytes from `alphabet`, arbitrary bytes, the
well-formed `pieces` (the first 14), or any of `pieces`.
-/
private def samples (count : Nat) (seed : UInt64) : List (List UInt8) := Id.run do
  let mut s := seed
  let mut out := #[]
  for _ in [0:count] do
    s := xorshift s
    let kind := s % 4
    s := xorshift s
    let len := 5 + (s % 16).toNat
    let mut l : List UInt8 := []
    for _ in [0:len] do
      s := xorshift s
      match kind with
      | 0 => l := alphabet[(s % alphabet.length.toUInt64).toNat]! :: l
      | 1 => l := (s >>> 32).toUInt8 :: l
      | 2 => l := pieces[(s % 14).toNat]! ++ l
      | _ => l := pieces[(s % pieces.size.toUInt64).toNat]! ++ l
    out := out.push l
  return out.toList

private def sampled : List (List UInt8) := samples 30000 0x9E3779B97F4A7C15

-- The sample reaches both answers often.
#guard (sampled.filter wf).length > 3000
#guard (sampled.filter (!wf ·)).length > 3000

/-- info: [] -/
#guard_msgs in
#eval (disagreements sampled).take 5

end Differential
