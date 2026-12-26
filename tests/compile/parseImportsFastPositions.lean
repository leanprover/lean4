module
import Lean.Elab.ParseImportsFast

/-!
Check that scanning import names and comments preserves parser state and stops at the
same byte positions for ASCII, escaped and Unicode identifiers.
-/

open Lean ParseImports

private def check (text : String) (start stop : Nat) : IO Unit := do
  let s : State :=
    { imports := #[{ module := `Init }], pos := ⟨start⟩, isMeta := true, isModule := true,
      importAll := true, isExported := true, error? := some "preserved", badModifier := true }
  let r := takeUntil (· == '.') text s
  unless r.pos.byteIdx == stop && r.isMeta && r.isModule && r.isExported && r.importAll &&
      r.error? == s.error? && r.badModifier && r.imports.map Import.module == #[`Init] do
    throw <| IO.userError s!"incorrect result for {repr text}"

public def main : IO Unit := do
  for i in [:256] do
    let c := Char.ofNat i
    unless isIdRestFast c == isIdRest c do
      throw <| IO.userError s!"wrong identifier classification for {repr c}"
    let middle := String.singleton c
    check ("x" ++ middle ++ "𝕜.y") 0 (if c == '.' then 1 else 5 + middle.utf8ByteSize)
    check ("α" ++ middle ++ ".") 2 (if c == '.' then 2 else 2 + middle.utf8ByteSize)
  check "" 0 0
  check "." 0 0
  check ".αβ.γ" 1 5
  check "a𝕜b" 1 6
  check "a𝕜b" 6 6
  check "a𝕜b" 7 7
  let long := String.ofList <| List.replicate 65536 'a'
  check (long ++ "β.x") 4 65538
  check "short" (2^64 + 1) (2^64 + 1)
  let text := "module\nprelude\n-- α𝕜\npublic meta import all Foo.«a.b».α₁\nimport A.B\n"
  let s := ParseImports.main text (whitespace text {})
  unless s.error?.isNone && s.pos.byteIdx == text.utf8ByteSize &&
      s.imports.map Import.module == #[`Foo.«a.b».α₁, `A.B] && s.imports[0]!.isMeta &&
      s.imports[0]!.isExported && s.imports[0]!.importAll && !s.imports[1]!.isMeta &&
      !s.imports[1]!.isExported && !s.imports[1]!.importAll do
    throw <| IO.userError "incorrect import modifiers"
  let bad := "import Foo.«α"
  let s := ParseImports.main bad (whitespace bad {})
  unless s.error? == some "unterminated identifier escape" && s.pos.byteIdx == bad.utf8ByteSize do
    throw <| IO.userError "incorrect location for unfinished escape"
