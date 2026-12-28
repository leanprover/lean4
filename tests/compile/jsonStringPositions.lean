module
import Lean.Data.Json.Parser

/-! Compare JSON string parsing with the character loop, including error positions after UTF-8. -/

open Lean

private def check (body : String) : IO Unit := do
  let before := "λ\""
  let s := before ++ body
  let start := s.pos! ⟨before.utf8ByteSize⟩
  let parse (p : Std.Internal.Parsec.String.Parser String) :=
    match p ⟨s, start⟩ with
    | .success it res => (true, it.2.offset, res)
    | .error it err => (false, it.2.offset, toString err)
  unless parse Json.Parser.str == parse (Json.Parser.strCore "") do
    throw <| IO.userError s!"JSON string parsing differs for {repr body}"

public def main : IO Unit := do
  for s in ["\"tail", "abc\"tail", "aλ𝕜\"tail", "λ\\t𝕜\"", "\\ud835\\udd5c\"",
            "a\\\"b\\\\c\"", "", "未完", "λ\\z", "x\\u0", "x\\u0g00", "𝕜\\"] do
    check s
  for i in [:32] do
    check ("λ" ++ String.singleton (Char.ofNat i) ++ "\"")
  let long := String.ofList (List.replicate 65536 'a')
  check (long ++ "\"")
  check (long ++ "\\n\"")
