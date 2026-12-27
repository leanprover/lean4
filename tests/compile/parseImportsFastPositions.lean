module
import Lean.Elab.ParseImportsFast

/-! Check byte positions and import modifiers across comments and escaped identifiers. -/

open Lean ParseImports

public def main : IO Unit := do
  let text := "module\nprelude\n-- α𝕜\npublic meta import all Foo.«a.b».α₁\nimport A.B\n"
  let s := ParseImports.main text (whitespace text {})
  let expected : Array Import := #[
    { module := `Foo.«a.b».α₁, isMeta := true, isExported := true, importAll := true },
    { module := `A.B, isExported := false }]
  unless s.error?.isNone && s.pos == text.rawEndPos && s.imports == expected do
    throw <| IO.userError "incorrect imports or end position"
  let bad := "import Foo.«α"
  let s := ParseImports.main bad (whitespace bad {})
  unless s.error? == some "unterminated identifier escape" && s.pos == bad.rawEndPos do
    throw <| IO.userError "incorrect error or end position for unfinished escape"
