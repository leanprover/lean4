/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Joachim Breitner
-/
module

prelude
public import Init.Data.ByteArray.Basic
public import Init.Meta.Defs
-- for inlining `isTokAt` into the parser
public import Init.Data.String.PosRaw
import Init.While
import Init.Data.String.Basic
import Init.Data.String.Search
import Init.Data.ToString.Macro
import Init.Data.List.Impl

/-!
The lexical layer of raw terms (see `Lean.Elab.RawTerm.Parser`): functions on the UTF-8 bytes of
the input and positions in it, which know nothing about terms. Positions past the end of the
input read as byte `0`.
-/

public section

namespace Lean.Elab.RawTerm

/-- A lexical error at a byte position. -/
structure LexError where
  pos : Nat
  msg : String
  hint? : Option String := none

/-- A lexed value and the position after it. -/
structure Lexed (α : Type) where
  val : α
  stop : Nat

@[inline] def byteAt (inp : ByteArray) (i : Nat) : UInt8 :=
  if h : i < inp.size then inp[i] else 0

/-- Decode the UTF-8 character at `i`, returning it and its byte length. -/
@[inline] def decodeAt (inp : ByteArray) (i : Nat) : Char × Nat :=
  let b0 := byteAt inp i
  if b0 < 0x80 then (Char.ofNat b0.toNat, 1) -- ASCII
  else if b0 < 0xE0 then -- two-byte sequence
    let c := ((b0.toNat &&& 0x1F) <<< 6) ||| (byteAt inp (i+1)).toNat &&& 0x3F
    (Char.ofNat c, 2)
  else if b0 < 0xF0 then -- three-byte sequence
    let c := ((b0.toNat &&& 0x0F) <<< 12) ||| (((byteAt inp (i+1)).toNat &&& 0x3F) <<< 6) |||
      ((byteAt inp (i+2)).toNat &&& 0x3F)
    (Char.ofNat c, 3)
  else
    let c := ((b0.toNat &&& 0x07) <<< 18) ||| (((byteAt inp (i+1)).toNat &&& 0x3F) <<< 12) |||
      (((byteAt inp (i+2)).toNat &&& 0x3F) <<< 6) ||| ((byteAt inp (i+3)).toNat &&& 0x3F)
    (Char.ofNat c, 4)

@[inline] def isDigitB (b : UInt8) : Bool := b ≥ 48 && b ≤ 57 -- `0`–`9`

@[inline] def isIdFirst (c : Char) : Bool := c.isAlpha || c == '_' || isLetterLike c
@[inline] def isIdRest (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || c == '!' || c == '?' || isLetterLike c ||
    isSubScriptAlnum c

/-- Skip whitespace and comments (`-- …` and non-nesting `/- … -/`). -/
partial def skipWs (inp : ByteArray) (i : Nat) : Nat :=
  let b := byteAt inp i
  -- space, newline, tab, carriage return
  if b == 32 || b == 10 || b == 9 || b == 13 then skipWs inp (i+1)
  else if b == 45 && byteAt inp (i+1) == 45 then -- `--`
    skipWs inp (toEol (i+2))
  else if b == 47 && byteAt inp (i+1) == 45 then -- `/-`
    skipWs inp (toEnd (i+2))
  else i
where
  toEol (i : Nat) : Nat :=
    if i ≥ inp.size then i else if byteAt inp i == 10 then i+1 else toEol (i+1) -- newline
  toEnd (i : Nat) : Nat :=
    if i ≥ inp.size then i
    else if byteAt inp i == 45 && byteAt inp (i+1) == 47 then i+2 else toEnd (i+1) -- `-/`

/-- Scan one name component starting at `i`; returns its end, or `i` if there is none. -/
partial def scanComponent (inp : ByteArray) (i : Nat) (allowNum : Bool) : Nat :=
  let b := byteAt inp i
  if b == 0xC2 && byteAt inp (i+1) == 0xAB then -- `«`
    let rec go (j : Nat) : Nat :=
      if j ≥ inp.size then j
      else if byteAt inp j == 0xC2 && byteAt inp (j+1) == 0xBB then j+2 else go (j+1) -- `»`
    go (i+2)
  else if isDigitB b then
    if allowNum then
      let rec digits (j : Nat) : Nat := if isDigitB (byteAt inp j) then digits (j+1) else j
      digits i
    else i
  else
    let (c, n) := decodeAt inp i
    if b == 0 || !isIdFirst c then i
    else
      let rec rest (j : Nat) : Nat :=
        let b := byteAt inp j
        if b < 0x80 then -- ASCII
          -- ASCII fast path: [A-Za-z0-9_'!?]
          if (b ≥ 97 && b ≤ 122) || (b ≥ 65 && b ≤ 90) || isDigitB b || b == 95 || b == 39 ||
              b == 33 || b == 63 then rest (j+1) else j
        else
          let (c, n) := decodeAt inp j
          if isIdRest c then rest (j+n) else j
      rest (i+n)

/-- Scan a (possibly dotted) name starting at `i`; returns its end (`i` if there is none). -/
partial def scanName (inp : ByteArray) (i : Nat) : Nat :=
  let e := scanComponent inp i false
  if e == i then i else loop e
where
  loop (e : Nat) : Nat :=
    if byteAt inp e == 46 then -- `.`
      let e' := scanComponent inp (e+1) true
      if e' == e+1 then e else loop e'
    else e

def substr (inp : ByteArray) (s e : Nat) : String :=
  String.fromUTF8! (inp.extract s e)

/-- Build the `Name` for the (already scanned) range `[s, e)`. -/
partial def mkNameOf (inp : ByteArray) (s e : Nat) : Name :=
  go .anonymous s
where
  go (acc : Name) (i : Nat) : Name :=
    let ce := scanComponent inp i true
    let acc :=
      if byteAt inp i == 0xC2 then .str acc (substr inp (i+2) (ce-2)) -- `«`
      else if isDigitB (byteAt inp i) then .num acc (substr inp i ce).toNat!
      else .str acc (substr inp i ce)
    if ce < e then go acc (ce+1) else acc

/-- Whether bytes `i`, `i+1`, … of `tok` are at `p + i`, … -/
partial def isTokAtFrom (inp : ByteArray) (p : Nat) (tok : String) (i : Nat) : Bool :=
  go i
where
  go (i : Nat) : Bool :=
    if h : (⟨i⟩ : String.Pos.Raw) < tok.rawEndPos then
      byteAt inp (p + i) == tok.getUTF8Byte ⟨i⟩ h && go (i + 1)
    else true

/-- Is the token `tok` (not empty) at position `p`? (Compares bytes, without allocating.) -/
@[inline] def isTokAt (inp : ByteArray) (p : Nat) (tok : String) : Bool :=
  -- the first byte inline: most checks fail there
  if h : (0 : String.Pos.Raw) < tok.rawEndPos then
    byteAt inp p == tok.getUTF8Byte 0 h && isTokAtFrom inp p tok 1
  else true

/-- Is the keyword `kw` at position `p`, and not the start of a longer name? -/
@[inline] def isKwAt (inp : ByteArray) (p : Nat) (kw : String) : Bool :=
  isTokAt inp p kw &&
    let q := p + kw.utf8ByteSize
    let b := byteAt inp q
    b != 46 && (b == 0 || !isIdRest (decodeAt inp q).1) -- `.`

/-- Is the anonymous binder name `_` (and not a name starting with `_`) at position `p`? -/
@[inline] def isUnderscoreAt (inp : ByteArray) (p : Nat) : Bool :=
  byteAt inp p == 95 && !(isIdRest (decodeAt inp (p+1)).1) -- `_`

/-- The decimal numeral at position `p`, if any. -/
def scanNat (inp : ByteArray) (p : Nat) : Option (Lexed Nat) := Id.run do
  let mut e := p
  let mut n := 0
  while isDigitB (byteAt inp e) do
    n := n * 10 + (byteAt inp e - 48).toNat
    e := e + 1
  if e == p then none else some { val := n, stop := e }

/-- The name at position `p` (see `scanName`), if any. -/
def scanNameAt? (inp : ByteArray) (p : Nat) : Option (Lexed Name) :=
  let e := scanName inp p
  if e == p then none else some { val := mkNameOf inp p e, stop := e }

/-- The meta-let name after the `$` at position `p`, if there is one. -/
def metaNameAt? (inp : ByteArray) (p : Nat) : Option Name :=
  if byteAt inp p == 36 then (scanNameAt? inp (p + 1)).map (·.val) else none -- `$`

/-- The bracket that opens a binder group. -/
inductive BinderBracket where
  | paren | brace | bracket | strict

/-- The opening and closing tokens of a binder bracket. -/
def BinderBracket.tokens : BinderBracket → String × String
  | .paren => ("(", ")") | .brace => ("{", "}") | .bracket => ("[", "]") | .strict => ("⦃", "⦄")

/-- The bracket of a binder group at position `p`, if any. -/
def binderBracketAt? (inp : ByteArray) (p : Nat) : Option BinderBracket :=
  let b := byteAt inp p
  if b == 40 then some .paren -- `(`
  else if b == 123 then some .brace -- `{`
  else if b == 91 then some .bracket -- `[`
  else if isTokAt inp p "⦃" then some .strict
  else none

/-- The text after the `(` at position `p` up to the matching `)` (parentheses in strings or
comments are not special); `stop` is after the `)`. -/
def scanParenText (inp : ByteArray) (p : Nat) : Except LexError (Lexed String) := do
  let start := p + 1
  let mut i := start
  let mut depth := 1
  while depth > 0 do
    let b := byteAt inp i
    if b == 0 then throw { pos := p, msg := "unterminated parenthesis" }
    if b == 40 then depth := depth + 1 -- `(`
    if b == 41 then depth := depth - 1 -- `)`
    i := i + 1
  return { val := substr inp start (i - 1), stop := i }

def hexDigit? (b : UInt8) : Option Nat :=
  if 48 ≤ b && b ≤ 57 then some (b - 48).toNat -- `0`–`9`
  else if 97 ≤ b && b ≤ 102 then some (b - 87).toNat -- `a`–`f`
  else if 65 ≤ b && b ≤ 70 then some (b - 55).toNat -- `A`–`F`
  else none

/-- Decode the escape sequence after the `\` at `i - 1` in a string or byte array literal, returning
the character code and the position after the sequence. The escapes are those of Lean's string
literals, except that there are no string gaps and surrogates such as `\uD800` are rejected rather
than read as `\0`; `\uHHHH` only appears in string literals. -/
def decodeEscape (inp : ByteArray) (i : Nat) (allowU : Bool) : Except LexError (Lexed Nat) := do
  let err (msg : String) : LexError := { pos := i - 1, msg }
  let c := byteAt inp i
  if c == 110 then return { val := 10, stop := i + 1 } -- `n`
  if c == 116 then return { val := 9, stop := i + 1 } -- `t`
  if c == 114 then return { val := 13, stop := i + 1 } -- `r`
  if c == 92 || c == 34 || c == 39 then return { val := c.toNat, stop := i + 1 } -- `\\`, `"`, `'`
  if c == 120 then -- `xHH`
    if let (some h, some l) := (hexDigit? (byteAt inp (i+1)), hexDigit? (byteAt inp (i+2))) then
      return { val := h * 16 + l, stop := i + 3 }
    throw <| err "invalid escape sequence: `\\x` must be followed by two hexadecimal digits"
  else if c == 117 && allowU then -- `uHHHH`
    let ds := [1, 2, 3, 4].filterMap fun k => hexDigit? (byteAt inp (i+k))
    unless ds.length == 4 do
      throw <| err "invalid escape sequence: `\\u` must be followed by four hexadecimal digits"
    let v := ds.foldl (· * 16 + ·) 0
    -- Lean's lexer silently turns surrogates into `\0`
    unless v.IsValidChar do
      throw <| err s!"invalid escape sequence: `{substr inp (i - 1) (i + 5)}` is not a Unicode \
        scalar value"
    return { val := v, stop := i + 5 }
  else if c == 117 then -- `u`
    throw <| err "invalid escape sequence: byte array literals have no `\\u` escapes, use `\\x`"
  else
    throw <| err s!"invalid escape sequence, expected one of `\\n`, `\\t`, `\\r`, `\\\\`, \
      `\\\"`, `\\'`, \
      `\\xHH`{if allowU then ", `\\uHHHH`" else ""}"

/-- The string literal starting with `"` at `start`. -/
def scanStrLit (inp : ByteArray) (start : Nat) : Except LexError (Lexed String) := do
  let mut i := start + 1
  let mut s := ""
  repeat
    if i ≥ inp.size then
      throw { pos := start, msg := "unterminated string literal",
              hint? := some "the raw term ends at the first `⟧`, also inside string literals; \
                write `⟧` as `\\u27e7` there" }
    let b := byteAt inp i
    if b == 34 then break -- `"`
    if b == 92 then -- `\`
      let c ← decodeEscape inp (i+1) (allowU := true)
      s := s.push (Char.ofNat c.val); i := c.stop
    else
      let (c, n) := decodeAt inp i
      s := s.push c; i := i + n
  return { val := s, stop := i + 1 }

/-- The byte array literal starting with `b"` at `start`: ASCII characters and the escapes of string
literals, with `\xHH` for an arbitrary byte. -/
def scanByteArrayLit (inp : ByteArray) (start : Nat) : Except LexError (Lexed ByteArray) := do
  let mut i := start + 2
  let mut bs := ByteArray.empty
  repeat
    if i ≥ inp.size then throw { pos := start, msg := "unterminated byte array literal" }
    let b := byteAt inp i
    if b == 34 then break -- `"`
    if b == 92 then -- `\`
      let c ← decodeEscape inp (i+1) (allowU := false)
      bs := bs.push c.val.toUInt8; i := c.stop
    else if b < 128 then -- ASCII
      bs := bs.push b; i := i + 1
    else
      throw { pos := i, msg := "non-ASCII character in byte array literal, use `\\x` escapes" }
  return { val := bs, stop := i + 1 }

end Lean.Elab.RawTerm
