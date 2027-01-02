import Lean
/-! Tests natural number, string and byte array literals in raw terms: escapes, printing, and malformed literals. -/

open Lean Meta Elab

/-! ## Byte array literals -/

example : raw⟦ b"" ⟧ = ByteArray.empty := rfl
example : raw⟦ b"ab\x00\xff\xAB" ⟧ = b"ab\x00\xff\xab" := rfl
example : raw⟦ b"\"\\\'\n\t\r" ⟧ = b"\"\\'\n\t\r" := rfl

-- the kernel evaluates `ByteArray.size` and `ByteArray.getAsNat!` on the literal
example : (raw⟦ b"ab\x00\xff" ⟧).size = 4 := by decide
example : raw⟦ (@ByteArray.getAsNat! b"ab\x00\xff" 3) ⟧ = 255 := by decide

-- the parser builds the literal itself, not an application
#eval show MetaM Unit from do
  let r ← RawTerm.parse "b\"a\\x00\""
  unless r.expr == .lit (.byteArrayVal ⟨#[97, 0]⟩) do throwError "unexpected: {r.expr}"

-- a local `b` followed by a string literal is not a byte array literal
example : String → String := raw⟦ fun b : @String => (@String.append b "x") ⟧

/-- info: Try this:
  [apply] raw⟦ b"a\x00\"\n\x7f" ⟧ -/
#guard_msgs in
example : ByteArray := show_raw_term b"a\x00\"\n\x7f"

def bytes : ByteArray := raw⟦ b"\x01\x02" ⟧

/--
info: type:
@ByteArray
value:
b"\x01\x02"
-/
#guard_msgs in
#print raw bytes

-- all 256 bytes print and parse back to the same literal
#eval show MetaM Unit from do
  let e := Expr.lit (.byteArrayVal ⟨(List.range 256).toArray.map (·.toUInt8)⟩)
  if let some err ← RawTerm.roundtrip e then throwError err

/-- error: unterminated byte array literal -/
#guard_msgs in
example : ByteArray := raw⟦ b"ab ⟧

/-- error: non-ASCII character in byte array literal, use `\x` escapes -/
#guard_msgs in
example : ByteArray := raw⟦ b"é" ⟧

/-- error: invalid escape sequence: byte array literals have no `\u` escapes, use `\x` -/
#guard_msgs in
example : ByteArray := raw⟦ b"\u0041" ⟧

/-- error: invalid escape sequence, expected one of `\n`, `\t`, `\r`, `\\`, `\"`, `\'`, `\xHH` -/
#guard_msgs in
example : ByteArray := raw⟦ b"\q" ⟧

/-! ## String literals -/

example : raw⟦ "a\rb\'c\x41\u03bb\u03BB" ⟧ = "a\rb'cAλλ" := rfl

-- an actual NUL character inside a literal is part of it
#eval show MetaM Unit from do
  let r ← RawTerm.parse "\"a\x00b\""
  unless r.expr == mkStrLit "a\x00b" do throwError "unexpected: {r.expr}"
  let r ← RawTerm.parse "b\"a\x00b\""
  unless r.expr == .lit (.byteArrayVal ⟨#[97, 0, 98]⟩) do throwError "unexpected: {r.expr}"

-- control characters and `⟧` are printed as `\uHHHH`, and read back
/-- info: Try this:
  [apply] raw⟦ "a\u0001\u27e7\r\n" ⟧ -/
#guard_msgs in
example : String := show_raw_term "a\x01⟧\r\n"

#eval show MetaM Unit from do
  let e := mkStrLit (String.ofList ((List.range 128).map Char.ofNat ++ ['⟧', 'λ', '𝔸']))
  if let some err ← RawTerm.roundtrip e then throwError err

/-- error: invalid escape sequence, expected one of `\n`, `\t`, `\r`, `\\`, `\"`, `\'`, `\xHH`, `\uHHHH` -/
#guard_msgs in
example : String := raw⟦ "a\qb" ⟧

/-- error: invalid escape sequence: `\x` must be followed by two hexadecimal digits -/
#guard_msgs in
example : String := raw⟦ "a\xg0" ⟧

/-- error: invalid escape sequence: `\uD800` is not a Unicode scalar value -/
#guard_msgs in
example : String := raw⟦ "a\uD800" ⟧

/-- error: invalid escape sequence: `\u` must be followed by four hexadecimal digits -/
#guard_msgs in
example : String := raw⟦ "a\u{41}" ⟧

/-! ## Natural number literals -/

-- short numerals, and long ones that the lexer converts with `String.toNat?`
#eval show MetaM Unit from do
  for n in [0, 7, 9999999999999999999, 10000000000000000000, 18446744073709551615,
      18446744073709551616, 10 ^ 63, 10 ^ 64, 10 ^ 100 + 1, 3 ^ 10000] do
    let r ← RawTerm.parse (toString n)
    unless r.expr == .lit (.natVal n) do throwError "unexpected: {r.expr} for {n}"

example : raw⟦ 18446744073709551616 ⟧ = 2 ^ 64 := rfl
