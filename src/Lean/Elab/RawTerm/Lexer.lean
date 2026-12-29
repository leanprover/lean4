/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Joachim Breitner
-/
module

prelude
public import Init.Data.ByteArray.Basic
public import Init.Meta.Defs
-- for inlining `isTokAt` and friends into the parser
public import Init.Data.String.Basic
import Init.While
import Init.Data.String.Search
import Init.Data.ToString.Macro
import Init.Data.List.Impl

/-!
The lexical layer of raw terms (see `Lean.Elab.RawTerm.Parser`): functions on the input string and
byte positions in it, which know nothing about terms. Positions past the end of the input read as
byte `0`.
-/

public section

namespace Lean.Elab.RawTerm

/-- A lexical error at a position. -/
structure LexError where
  pos : String.Pos.Raw
  msg : String
  hint? : Option String := none

/-- A lexed value and the position after it. -/
structure Lexed (α : Type) where
  val : α
  stop : String.Pos.Raw

@[inline] def byteAt (inp : String) (p : String.Pos.Raw) : UInt8 :=
  if h : p < inp.rawEndPos then inp.getUTF8Byte p h else 0

/-- The end of the character at `p`, or `p` at the end of the input. Error ranges end there, as
they must end at a character boundary. -/
def charEnd (inp : String) (p : String.Pos.Raw) : String.Pos.Raw :=
  if p.atEnd inp then p else p.next inp

@[inline] def isDigitB (b : UInt8) : Bool := '0'.toUInt8 ≤ b && b ≤ '9'.toUInt8

/-- Whether bytes `i`, `i+1`, … of `tok` are at `p + i`, … -/
partial def isTokAtFrom (inp : String) (p : String.Pos.Raw) (tok : String) (i : String.Pos.Raw) :
    Bool :=
  if h : i < tok.rawEndPos then
    byteAt inp (i.offsetBy p) == tok.getUTF8Byte i h && isTokAtFrom inp p tok i.inc
  else true

/-- Is the token `tok` (not empty) at position `p`? (Compares bytes, without allocating.) -/
@[inline] def isTokAt (inp : String) (p : String.Pos.Raw) (tok : String) : Bool :=
  -- the first byte inline: most checks fail there
  if h : 0 < tok.rawEndPos then
    byteAt inp p == tok.getUTF8Byte 0 h && isTokAtFrom inp p tok ⟨1⟩
  else true

/-- Is a character that may continue an identifier (`isIdRest`) at `p`? -/
@[inline] def isIdRestAt (inp : String) (p : String.Pos.Raw) : Bool :=
  let b := byteAt inp p
  if b < 0x80 then isIdRestAscii b else isIdRest (p.get inp)

/-- Skip whitespace and comments (`-- …` and non-nesting `/- … -/`). -/
partial def skipWs (inp : String) (i : String.Pos.Raw) : String.Pos.Raw :=
  let b := byteAt inp i
  if b == ' '.toUInt8 || b == '\n'.toUInt8 || b == '\t'.toUInt8 || b == '\r'.toUInt8 then
    skipWs inp i.inc
  else if isTokAt inp i "--" then skipWs inp (toEol (i + "--"))
  else if isTokAt inp i "/-" then skipWs inp (toEnd (i + "/-"))
  else i
where
  toEol (i : String.Pos.Raw) : String.Pos.Raw :=
    if i.atEnd inp then i else if byteAt inp i == '\n'.toUInt8 then i.inc else toEol i.inc
  toEnd (i : String.Pos.Raw) : String.Pos.Raw :=
    if i.atEnd inp then i else if isTokAt inp i "-/" then i + "-/" else toEnd i.inc

/-- The decimal numeral at position `p`, if any. -/
def scanNat (inp : String) (p : String.Pos.Raw) : Option (Lexed Nat) := Id.run do
  let mut e := p
  let mut n := 0
  while isDigitB (byteAt inp e) do
    n := n * 10 + (byteAt inp e - '0'.toUInt8).toNat
    e := e.inc
  if e == p then none else some { val := n, stop := e }

/-- The name component at `i`, appended to `acc`: an identifier, a quoted `«…»` or, if `allowNum`,
a numeral. -/
partial def scanComponent (inp : String) (acc : Name) (i : String.Pos.Raw) (allowNum : Bool) :
    Except LexError (Option (Lexed Name)) := do
  if isTokAt inp i "«" then
    let start := i + "«"
    let stop := toClose start
    if stop.atEnd inp then throw { pos := i, msg := "unterminated identifier escape `«`" }
    return some { val := .str acc (String.Pos.Raw.extract inp start stop), stop := stop + "»" }
  let b := byteAt inp i
  if isDigitB b then
    unless allowNum do return none
    return (scanNat inp i).map fun n => { n with val := .num acc n.val }
  if b == 0 then return none
  let c := i.get inp
  unless isIdFirst c do return none
  let stop := rest (i + c)
  return some { val := .str acc (String.Pos.Raw.extract inp i stop), stop }
where
  toClose (j : String.Pos.Raw) : String.Pos.Raw :=
    if j.atEnd inp || isTokAt inp j "»" then j else toClose (j.next inp)
  rest (j : String.Pos.Raw) : String.Pos.Raw :=
    let b := byteAt inp j
    if b < 0x80 then
      if isIdRestAscii b then rest j.inc else j
    else
      let c := j.get inp
      if isIdRest c then rest (j + c) else j

/-- The (possibly dotted) name at `p`, if any. Its first component cannot be a numeral. -/
partial def scanName? (inp : String) (p : String.Pos.Raw) :
    Except LexError (Option (Lexed Name)) := do
  let some c ← scanComponent inp .anonymous p false | return none
  loop c
where
  loop (c : Lexed Name) : Except LexError (Option (Lexed Name)) := do
    if byteAt inp c.stop == '.'.toUInt8 then
      if let some c' ← scanComponent inp c.val c.stop.inc true then return ← loop c'
    return some c

/-- Is the keyword `kw` at position `p`, and not the start of a longer name? -/
@[inline] def isKwAt (inp : String) (p : String.Pos.Raw) (kw : String) : Bool :=
  isTokAt inp p kw &&
    let q := p + kw
    byteAt inp q != '.'.toUInt8 && !isIdRestAt inp q

/-- Is the anonymous binder name `_` (and not a name starting with `_`) at position `p`? -/
@[inline] def isUnderscoreAt (inp : String) (p : String.Pos.Raw) : Bool :=
  byteAt inp p == '_'.toUInt8 && !isIdRestAt inp p.inc

/-- The meta-let name after the `$` at position `p`, if there is one. -/
def metaNameAt? (inp : String) (p : String.Pos.Raw) : Option Name :=
  if byteAt inp p == '$'.toUInt8 then
    match scanName? inp p.inc with
    | .ok (some l) => some l.val
    | _ => none
  else none

/-- The bracket that opens a binder group. -/
inductive BinderBracket where
  | paren | brace | bracket | strict

/-- The opening and closing tokens of a binder bracket. -/
def BinderBracket.tokens : BinderBracket → String × String
  | .paren => ("(", ")") | .brace => ("{", "}") | .bracket => ("[", "]") | .strict => ("⦃", "⦄")

/-- The bracket of a binder group at position `p`, if any. -/
def binderBracketAt? (inp : String) (p : String.Pos.Raw) : Option BinderBracket :=
  let b := byteAt inp p
  if b == '('.toUInt8 then some .paren
  else if b == '{'.toUInt8 then some .brace
  else if b == '['.toUInt8 then some .bracket
  else if isTokAt inp p "⦃" then some .strict
  else none

def hexDigit? (b : UInt8) : Option Nat :=
  if '0'.toUInt8 ≤ b && b ≤ '9'.toUInt8 then some (b - '0'.toUInt8).toNat
  else if 'a'.toUInt8 ≤ b && b ≤ 'f'.toUInt8 then some (b - 'a'.toUInt8 + 10).toNat
  else if 'A'.toUInt8 ≤ b && b ≤ 'F'.toUInt8 then some (b - 'A'.toUInt8 + 10).toNat
  else none

/-- Decode the escape sequence starting with the `\` at `bs` in a string or byte array literal,
returning the character code and the position after the sequence. The escapes are those of Lean's
string literals, except that there are no string gaps and surrogates such as `\uD800` are rejected
rather than read as `\0`; `\uHHHH` only appears in string literals. -/
def decodeEscape (inp : String) (bs : String.Pos.Raw) (allowU : Bool) :
    Except LexError (Lexed Nat) := do
  let err (msg : String) : LexError := { pos := bs, msg }
  let i := bs.inc
  let c := byteAt inp i
  if c == 'n'.toUInt8 then return { val := '\n'.toNat, stop := i.inc }
  if c == 't'.toUInt8 then return { val := '\t'.toNat, stop := i.inc }
  if c == 'r'.toUInt8 then return { val := '\r'.toNat, stop := i.inc }
  if c == '\\'.toUInt8 || c == '"'.toUInt8 || c == '\''.toUInt8 then
    return { val := c.toNat, stop := i.inc }
  if c == 'x'.toUInt8 then
    let hi := hexDigit? (byteAt inp i.inc)
    if let (some h, some l) := (hi, hexDigit? (byteAt inp (i.increaseBy 2))) then
      return { val := h * 16 + l, stop := i.increaseBy 3 }
    throw <| err "invalid escape sequence: `\\x` must be followed by two hexadecimal digits"
  else if c == 'u'.toUInt8 && allowU then
    let ds := [1, 2, 3, 4].filterMap fun k => hexDigit? (byteAt inp (i.increaseBy k))
    unless ds.length == 4 do
      throw <| err "invalid escape sequence: `\\u` must be followed by four hexadecimal digits"
    let v := ds.foldl (· * 16 + ·) 0
    let stop := i.increaseBy 5
    -- Lean's lexer silently turns surrogates into `\0`
    unless v.IsValidChar do
      throw <| err s!"invalid escape sequence: `{String.Pos.Raw.extract inp bs stop}` is not a \
        Unicode scalar value"
    return { val := v, stop }
  else if c == 'u'.toUInt8 then
    throw <| err "invalid escape sequence: byte array literals have no `\\u` escapes, use `\\x`"
  else
    throw <| err s!"invalid escape sequence, expected one of `\\n`, `\\t`, `\\r`, `\\\\`, \
      `\\\"`, `\\'`, \
      `\\xHH`{if allowU then ", `\\uHHHH`" else ""}"

/-- The string literal starting with `"` at `start`. -/
def scanStrLit (inp : String) (start : String.Pos.Raw) : Except LexError (Lexed String) := do
  let mut i := start.inc
  let mut s := ""
  repeat
    if i.atEnd inp then
      throw { pos := start, msg := "unterminated string literal",
              hint? := some "the raw term ends at the first `⟧`, also inside string literals; \
                write `⟧` as `\\u27e7` there" }
    let b := byteAt inp i
    if b == '"'.toUInt8 then break
    if b == '\\'.toUInt8 then
      let c ← decodeEscape inp i (allowU := true)
      s := s.push (Char.ofNat c.val); i := c.stop
    else
      let c := i.get inp
      s := s.push c; i := i + c
  return { val := s, stop := i.inc }

/-- The byte array literal starting with `b"` at `start`: ASCII characters and the escapes of string
literals, with `\xHH` for an arbitrary byte. -/
def scanByteArrayLit (inp : String) (start : String.Pos.Raw) :
    Except LexError (Lexed ByteArray) := do
  let mut i := start + "b\""
  let mut bs := ByteArray.empty
  repeat
    if i.atEnd inp then throw { pos := start, msg := "unterminated byte array literal" }
    let b := byteAt inp i
    if b == '"'.toUInt8 then break
    if b == '\\'.toUInt8 then
      let c ← decodeEscape inp i (allowU := false)
      bs := bs.push c.val.toUInt8; i := c.stop
    else if b < 0x80 then
      bs := bs.push b; i := i.inc
    else
      throw { pos := i, msg := "non-ASCII character in byte array literal, use `\\x` escapes" }
  return { val := bs, stop := i.inc }

end Lean.Elab.RawTerm
