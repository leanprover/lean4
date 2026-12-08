import Lean

/-!
Tests for byte array literals in `Lean.Expr` and the kernel (#16898): the `b"..."` syntax, kernel
and `whnf` evaluation of `ByteArray.size` and `ByteArray.getAsNat!` on literals, the kernel-friendly
`ByteArray.decEq`, `String.decEq` and UTF-8 validation, and compilation of literals.
-/

/-! Syntax and pretty printing -/

/-- info: b"abc\x00\xff\n\"\\" : ByteArray -/
#guard_msgs in
#check b"abc\x00\xff\n\"\\"

/-- info: b"" : ByteArray -/
#guard_msgs in
#check b""

/-- info: b"\x01\x02" -/
#guard_msgs in
#eval b"\x01\x02"

/-- info: true -/
#guard_msgs in
#eval b"\t\r\n\'\"\\" == ⟨#[9, 13, 10, 39, 34, 92]⟩

/-! String gaps work as in string literals. -/

example : b"ab\
    cd\x00" = b"abcd\x00" := rfl

example : b"ab\
    cd".size = 4 := by decide

open Lean in
def parseTerm (s : String) : CoreM Unit := do
  match Parser.runParserCategory (← getEnv) `term s with
  | .ok stx => logInfo m!"{stx}"
  | .error e => logInfo m!"{e}"

/-- info: <input>:1:2: non-ASCII character in byte string literal, use `\x` escapes -/
#guard_msgs in
#eval parseTerm "b\"ä\""

/-- info: <input>:1:3: invalid escape sequence in byte string literal -/
#guard_msgs in
#eval parseTerm "b\"\\u0041\""

/-- info: <input>:1:0: unterminated byte string literal -/
#guard_msgs in
#eval parseTerm "b\"abc"

/-- `b` followed by a space is still an application. -/
example (b : String → Nat) : b "x" = b "x" := rfl

/-- The literal is a `Literal.byteArrayVal`. -/
example : True := by
  run_tac do
    let e ← Lean.Elab.Term.elabTerm (← `(b"ab")) none
    unless e matches .lit (.byteArrayVal _) do throwError "not a literal: {e}"
  trivial

/-! `byteStr` in user syntax -/

syntax "bytes!" byteStr : term
macro_rules | `(bytes! $x) => `(ByteArray.size $x)
example : bytes! b"abcd" = 4 := rfl

open Lean in
/-- Byte string literals are `ByteStrLit`s also in term antiquotations. -/
example (x : ByteStrLit) : MacroM Term := do
  let `($y:byteStr) ← `($x:byteStr) | Macro.throwUnsupported
  return ⟨Syntax.mkStrLit (toString y.getByteArray.size)⟩

/-! Kernel reduction -/

example : b"abc".size = 3 := rfl
example : b"abc".getAsNat! 0 = 97 := rfl
example : b"abc".getAsNat! 3 = 0 := rfl
example : b"abc".getAsNat! (2 ^ 100) = 0 := rfl
example : b"\xff".getAsNat! 0 = 255 := rfl
example : b"ab" = ⟨#[97, 98]⟩ := rfl
example : b"ab".data = #[97, 98] := rfl
example : b"ab".push 99 = b"abc" := rfl
example : "abc".toByteArray = b"abc" := rfl
example : "äb".toByteArray = b"\xc3\xa4b" := rfl
example : "ab" = String.ofList ['a', 'b'] := rfl
example : "ab" = String.ofByteArray b"ab" (String.isValidUTF8 "ab") := rfl
-- Recursors on literals go through structure eta and the projections
example : String.rec (motive := fun _ => ByteArray) (fun b _ => b) "äb" = b"\xc3\xa4b" := rfl
example : ByteArray.rec (motive := fun _ => Nat) (fun d => d.size) b"abc" = 3 := rfl
example : ByteArray.rec (motive := fun _ => Nat) (fun d => d.size) b"abc" = 3 := by decide
example : (match "ab" with | ⟨b, _⟩ => b.size) = 2 := by decide

/-! The same via `decide`, which also uses `Meta.whnf` -/

example : b"abc".size = 3 := by decide
example : b"abc".getAsNat! 1 = 98 := by decide
example : b"abc" = b"abc" := by decide
example : b"abc" ≠ b"abd" := by decide
example : b"abc" ≠ b"ab" := by decide
example : b"ab" = [97, 98].toByteArray := by decide
example : "abc" = "abc" := by decide
example : "abc" ≠ "abd" := by decide
example : "äbc".utf8ByteSize = 4 := by decide

/-! UTF-8 validation -/

example : String.fromUTF8! b"abc" = "abc" := by decide
example : String.fromUTF8! b"abc" = "abc" := rfl
example : String.fromUTF8! b"\xc3\xa4b" = "äb" := by decide
example : String.fromUTF8? b"\xe2\x82\xac\xf0\x9f\x98\x80" = some "€😀" := by decide
example : String.fromUTF8? b"\xc3\x28" = none := by decide
example : String.fromUTF8? b"\xc3" = none := by decide
example : String.fromUTF8? b"\xed\xa0\x80" = none := by decide  -- surrogate
example : String.fromUTF8? b"\xc0\x80" = none := by decide      -- overlong
example : String.fromUTF8? b"\xf4\x90\x80\x80" = none := by decide  -- above U+10FFFF

/-! Tactics decide equalities of byte array literals -/

example : b"abc" ≠ b"abd" := by simp
example : b"a\x00" ≠ b"a" := by simp
example : (b"abc" = b"abc") = True := by simp
example : b"abc".size = 3 := by simp
example (b : ByteArray) : "".toByteArray ++ b = b := by simp
example (h : b"abc" = b"abd") : False := by simp at h
example (h : b"abc" = b"abd") : False := by cases h
example : b"abc" ≠ b"abd" := by grind
example (x : ByteArray) (h : x = b"abc") : x ≠ b"abd" := by grind

/-! Byte array literals in patterns, with equations like for `String` literals -/

def matchBytes : ByteArray → Nat
  | b"abc" => 1
  | b"" => 2
  | b"\x00\xff" => 3
  | _ => 4

/-- info: [1, 2, 3, 4] -/
#guard_msgs in
#eval [matchBytes b"abc", matchBytes b"", matchBytes b"\x00\xff", matchBytes b"q"]

example : matchBytes b"abc" = 1 := rfl
example : matchBytes b"q" = 4 := by decide
example : matchBytes b"\x00\xff" = 3 := by simp [matchBytes]
example (b : ByteArray) (h₁ : b ≠ b"abc") (h₂ : b ≠ b"") (h₃ : b ≠ b"\x00\xff") :
    matchBytes b = 4 := by simp [matchBytes, *]

/--
info: equations:
theorem matchBytes.eq_1 : matchBytes b"abc" = 1
theorem matchBytes.eq_2 : matchBytes b"" = 2
theorem matchBytes.eq_3 : matchBytes b"\x00\xff" = 3
theorem matchBytes.eq_4 : ∀ (x : ByteArray),
  (x = b"abc" → False) → (x = b"" → False) → (x = b"\x00\xff" → False) → matchBytes x = 4
-/
#guard_msgs in
#print equations matchBytes

def matchPair : ByteArray × Nat → Nat
  | (b"a", 0) => 1
  | (b"a", _) => 2
  | (_, n) => n

example : matchPair (b"a", 5) = 2 := by simp [matchPair]
example : matchPair (b"b", 5) = 5 := by simp [matchPair]

/-! Larger literals stay fast in the kernel -/

def big : ByteArray := b"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"

example : big.size = 256 := by decide +kernel
example : big ≠ big.set! 255 0 := by decide +kernel
example : (String.fromUTF8? big).isSome := by decide +kernel

theorem big_ne : big ≠ b"" := by decide

/-- info: 'big_ne' does not depend on any axioms -/
#guard_msgs in
#print axioms big_ne

/-! Runtime and compiled code -/

/-- Byte array literals in function bodies become closed terms rather than being rebuilt. -/
def getByte (i : Nat) : Nat := b"hello".getAsNat! i

/-- info: [104, 111] -/
#guard_msgs in
#eval [getByte 0, getByte 4]

def lit : ByteArray := b"x\x00y\xff"

/-- info: (4, 255, b"x\x00y\xff") -/
#guard_msgs in
#eval (lit.size, lit.getAsNat! 3, lit)

/-- info: [some "€", none] -/
#guard_msgs in
#eval [String.fromUTF8? b"\xe2\x82\xac", String.fromUTF8? b"\xff"]

/-- info: (true, false) -/
#guard_msgs in
#eval (decide (lit = b"x\x00y\xff"), decide (lit = b"x"))

/-! `ToExpr` produces literals -/

open Lean in
/-- info: b"\x00\x01" -/
#guard_msgs in
#eval show MetaM Unit from do logInfo m!"{toExpr (ByteArray.mk #[0, 1])}"
