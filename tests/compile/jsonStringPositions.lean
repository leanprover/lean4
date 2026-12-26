module
import Lean.Data.Json.Parser
/-!
Check the JSON string parser's result and byte position, including runs of ordinary characters,
escaped Unicode, embedded control characters, and failures after a nonempty prefix.
-/
open Lean

private def check (src : String) (ok : Bool) (offset : Nat) (expected : String) : IO Unit := do
  let actual := match Json.Parser.strCore "prefix" ⟨src, src.startPos⟩ with
    | .success it res => (true, it.2.offset.byteIdx, res)
    | .error it msg => (false, it.2.offset.byteIdx, toString msg)
  let parsed := match Json.Parser.str ⟨src, src.startPos⟩ with
    | .success it res => (true, it.2.offset.byteIdx, "prefix" ++ res)
    | .error it msg => (false, it.2.offset.byteIdx, toString msg)
  unless parsed == actual && actual == (ok, offset, expected) do
    throw <| IO.userError s!"incorrect string parse {repr actual}"

public def main : IO Unit := do
  check "\"\"" true 1 "prefix"
  check "aλ𝕜\\t\"end" true 10 "prefixaλ𝕜\t"
  check "\\ud835\\udd5c\"" true 13 "prefix𝕜"
  check "\\ud835x\"" true 8 "prefix\ufffdx"
  check "a\\\"b\\\\c\"" true 8 "prefixa\"b\\c"
  check "" false 0 "unexpected end of input"
  check "未完" false 6 "unexpected end of input"
  check "λ\n\"" false 3 "unexpected character in string"
  check "λ\\z" false 4 "illegal \\u escape"
  check "x\\u0" false 4 "unexpected end of input"
  check "x\\u0g00" false 5 "invalid hex character"
  for i in [:32] do
    check ("a" ++ String.singleton (Char.ofNat i) ++ "\"") false 2 "unexpected character in string"
  let long := String.ofList <| List.replicate 65536 'a'
  check (long ++ "\"x") true 65537 ("prefix" ++ long)
