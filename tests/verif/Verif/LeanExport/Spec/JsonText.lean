module

public import Verif.LeanExport.Spec.Json
import all Verif.LeanExport.Spec.Json

/-!
# The JSON grammar (RFC 8259), as a relation

`JsonText b v` says that the bytes `b` are a JSON text denoting the
value `v`.  The relation is the RFC's grammar written as inductive
rules over byte lists, by concatenation, one rule per production: it
describes which byte strings are JSON and what they mean, and says
nothing about how to find out.  It is not executable; the line scanner
the reader runs (`LeanExport.Scan.Scanner`) is proved against it
(`Verif.LeanExport.Proof.Line`), and `jsonText_det`
(`Verif.LeanExport.Proof.JsonParse`) says that it is unambiguous.

What the grammar fixes beyond the RFC's text:

* **Numbers are integers** (§6 without `frac` and `exp`): an optional
  minus, then `0` or a non-zero digit followed by digits.
* **Strings are Unicode text** (§7, §8.2): a string denotes the
  sequence of its characters, and a character is a Unicode scalar
  value (`Char`).  An unescaped character is its UTF-8 encoding, and
  must be at least U+0020 and neither `"` nor `\`; a `\uXXXX` escape
  denotes the character whose code point is `XXXX`, so an escape of a
  lone surrogate (`D800`–`DFFF`) denotes nothing and is no string;
  a surrogate pair `\uD8xx\uDCxx` denotes the one character it encodes.
  Bytes that are not UTF-8 are no string either.
* Whitespace is the RFC's four bytes, and may stand around every
  structural character and around the text.
-/

@[expose] public section

namespace LeanExport.Spec.Json

/-! ## Whitespace (§2) -/

/-- Insignificant whitespace: space, horizontal tab, line feed,
carriage return. -/
def IsWs (c : UInt8) : Prop := c = 0x20 ∨ c = 0x09 ∨ c = 0x0A ∨ c = 0x0D

/-- A run of whitespace. -/
def Ws (s : List UInt8) : Prop := ∀ c ∈ s, IsWs c

/-! ## Numbers (§6, integers only) -/

/-- A decimal digit. -/
def IsDigit (c : UInt8) : Prop := 0x30 ≤ c ∧ c ≤ 0x39

/-- The value of a run of decimal digits. -/
def digitsValue (ds : List UInt8) : Nat :=
  ds.foldl (fun n d => 10 * n + (d.toNat - 0x30)) 0

/-- `int = zero / ( digit1-9 *DIGIT )`, with its value. -/
inductive IntText : List UInt8 → Nat → Prop
  | zero : IntText [0x30] 0
  | digits {d : UInt8} {ds : List UInt8} : 0x31 ≤ d → d ≤ 0x39 → (∀ c ∈ ds, IsDigit c) →
      IntText (d :: ds) (digitsValue (d :: ds))

/-- `number = [ minus ] int`: no fraction, no exponent. -/
inductive NumberText : List UInt8 → Int → Prop
  | nonneg {s : List UInt8} {n : Nat} : IntText s n → NumberText s n
  | neg {s : List UInt8} {n : Nat} : IntText s n → NumberText (0x2D :: s) (-n)

/-! ## Strings (§7) -/

/-- The value of a hexadecimal digit, either case. -/
def hexValue? (c : UInt8) : Option Nat :=
  if 0x30 ≤ c ∧ c ≤ 0x39 then some (c.toNat - 0x30)
  else if 0x61 ≤ c ∧ c ≤ 0x66 then some (c.toNat - 0x61 + 10)
  else if 0x41 ≤ c ∧ c ≤ 0x46 then some (c.toNat - 0x41 + 10)
  else none

/-- `4HEXDIG`, with the value it spells. -/
inductive Hex4 : List UInt8 → Nat → Prop
  | mk {a b c d : UInt8} {va vb vc vd : Nat} :
      hexValue? a = some va → hexValue? b = some vb → hexValue? c = some vc →
      hexValue? d = some vd →
      Hex4 [a, b, c, d] (((va * 16 + vb) * 16 + vc) * 16 + vd)

/-- The two-character escapes: `\"`, `\\`, `\/`, `\b`, `\f`, `\n`,
`\r`, `\t`, by the byte after the backslash. -/
inductive ShortEscape : UInt8 → Char → Prop
  | quote : ShortEscape 0x22 '"'
  | backslash : ShortEscape 0x5C '\\'
  | slash : ShortEscape 0x2F '/'
  | backspace : ShortEscape 0x62 (Char.ofNat 0x08)
  | formfeed : ShortEscape 0x66 (Char.ofNat 0x0C)
  | linefeed : ShortEscape 0x6E '\n'
  | carriageReturn : ShortEscape 0x72 '\r'
  | tab : ShortEscape 0x74 '\t'

/-- One character of a string's contents, and its bytes. -/
inductive StrChar : List UInt8 → Char → Prop
  /-- an unescaped character: its UTF-8 encoding -/
  | unescaped {c : Char} : 0x20 ≤ c.val → c ≠ '"' → c ≠ '\\' →
      StrChar (String.utf8EncodeChar c) c
  /-- a two-character escape -/
  | escaped {e : UInt8} {c : Char} : ShortEscape e c → StrChar [0x5C, e] c
  /-- `\uXXXX`: the character with code point `XXXX` (none for a
  surrogate, which is no `Char`) -/
  | unicode {h : List UInt8} {c : Char} : Hex4 h c.val.toNat → StrChar (0x5C :: 0x75 :: h) c
  /-- `\uXXXX\uYYYY`, a high and a low surrogate: the character the
  pair encodes -/
  | surrogatePair {h₁ h₂ : List UInt8} {hi lo : Nat} {c : Char} :
      Hex4 h₁ hi → Hex4 h₂ lo → 0xD800 ≤ hi → hi < 0xDC00 → 0xDC00 ≤ lo → lo < 0xE000 →
      c.val.toNat = 0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00) →
      StrChar (0x5C :: 0x75 :: h₁ ++ 0x5C :: 0x75 :: h₂) c

/-- A string's contents: its characters, one after the other. -/
inductive StrChars : List UInt8 → List Char → Prop
  | nil : StrChars [] []
  | cons {s t : List UInt8} {c : Char} {cs : List Char} :
      StrChar s c → StrChars t cs → StrChars (s ++ t) (c :: cs)

/-- `string = quotation-mark *char quotation-mark`. -/
inductive StringText : List UInt8 → String → Prop
  | mk {body : List UInt8} {cs : List Char} :
      StrChars body cs → StringText (0x22 :: body ++ [0x22]) (String.ofList cs)

/-! ## Values, arrays and objects (§3–§5) -/

mutual

/-- A value. -/
inductive ValueText : List UInt8 → Json → Prop
  | null : ValueText [0x6E, 0x75, 0x6C, 0x6C] .null
  | true : ValueText [0x74, 0x72, 0x75, 0x65] (.bool .true)
  | false : ValueText [0x66, 0x61, 0x6C, 0x73, 0x65] (.bool .false)
  | num {s : List UInt8} {n : Int} : NumberText s n → ValueText s (.num n)
  | str {s : List UInt8} {t : String} : StringText s t → ValueText s (.str t)
  /-- `[ ]` -/
  | emptyArr {w : List UInt8} : Ws w → ValueText (0x5B :: w ++ [0x5D]) (.arr [])
  /-- `[ value *( , value ) ]` -/
  | arr {w₁ s w₂ : List UInt8} {xs : List Json} :
      Ws w₁ → ElementsText s xs → Ws w₂ → ValueText (0x5B :: w₁ ++ s ++ w₂ ++ [0x5D]) (.arr xs)
  /-- `{ }` -/
  | emptyObj {w : List UInt8} : Ws w → ValueText (0x7B :: w ++ [0x7D]) (.obj [])
  /-- `{ member *( , member ) }` -/
  | obj {w₁ s w₂ : List UInt8} {kvs : List (String × Json)} :
      Ws w₁ → MembersText s kvs → Ws w₂ → ValueText (0x7B :: w₁ ++ s ++ w₂ ++ [0x7D]) (.obj kvs)

/-- The elements of a non-empty array, separated by commas. -/
inductive ElementsText : List UInt8 → List Json → Prop
  | one {s : List UInt8} {v : Json} : ValueText s v → ElementsText s [v]
  | cons {s w₁ w₂ t : List UInt8} {v : Json} {vs : List Json} :
      ValueText s v → Ws w₁ → Ws w₂ → ElementsText t vs →
      ElementsText (s ++ w₁ ++ 0x2C :: w₂ ++ t) (v :: vs)

/-- `member = string name-separator value`. -/
inductive MemberText : List UInt8 → String × Json → Prop
  | mk {k w₁ w₂ s : List UInt8} {key : String} {v : Json} :
      StringText k key → Ws w₁ → Ws w₂ → ValueText s v →
      MemberText (k ++ w₁ ++ 0x3A :: w₂ ++ s) (key, v)

/-- The members of a non-empty object, separated by commas. -/
inductive MembersText : List UInt8 → List (String × Json) → Prop
  | one {s : List UInt8} {kv : String × Json} : MemberText s kv → MembersText s [kv]
  | cons {s w₁ w₂ t : List UInt8} {kv : String × Json} {kvs : List (String × Json)} :
      MemberText s kv → Ws w₁ → Ws w₂ → MembersText t kvs →
      MembersText (s ++ w₁ ++ 0x2C :: w₂ ++ t) (kv :: kvs)

end

/-! ## JSON texts (§2) -/

/-- `JSON-text = ws value ws`, over a byte list. -/
inductive TextBytes : List UInt8 → Json → Prop
  | mk {w₁ s w₂ : List UInt8} {v : Json} : Ws w₁ → ValueText s v → Ws w₂ →
      TextBytes (w₁ ++ s ++ w₂) v

/-- **The bytes `b` are a JSON text denoting `v`.** -/
def JsonText (b : ByteArray) (v : Json) : Prop := TextBytes b.data.toList v

end LeanExport.Spec.Json
