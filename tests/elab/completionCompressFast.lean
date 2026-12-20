import Lean.Server.Completion.CompletionItemCompression

/-!
`ResolvableCompletionList.compressFast` is a fast path for `(toJson l).compress` that the language
server uses for `textDocument/completion` responses. It must produce valid JSON with the same content
as `toJson`, also for strings that need escaping.
-/

open Lean Lsp

/-- A string with characters that must be escaped in JSON. -/
def specialText : String := "a\"b\\c\nd\te\x01«f»"

def range : Range := ⟨⟨1, 2⟩, ⟨3, 4⟩⟩

def list : ResolvableCompletionList := {
  isIncomplete := true
  items := #[
    { label := "plain" },
    {
      label := specialText
      detail? := some specialText
      documentation? := some { kind := .markdown, value := specialText }
      kind? := some .function
      textEdit? := some { newText := specialText, insert := range, replace := range }
      sortText? := some specialText
      data? := some {
        uri := s!"file:///{specialText}.lean"
        pos := ⟨5, 6⟩
        cPos? := some 7
        id? := some (.const (.mkSimple specialText))
      }
      tags? := some #[.deprecated]
    },
    {
      label := "fvar"
      data? := some {
        uri := "file:///a.lean"
        pos := ⟨0, 0⟩
        id? := some (.fvar ⟨.mkSimple specialText⟩)
      }
      tags? := some #[.deprecated, .deprecated]
    }
  ]
}

#guard (Json.parse list.compressFast).toOption == some (toJson list)
