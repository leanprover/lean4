/-!
Nested occurrences that differ only in `letE.nondep` are distinct auxiliary types, so the
exporter must keep `nondep` for the export to replay (#17268).
-/

set_option linter.unusedVariables false

inductive LetNest : Type
  | a : List (let x := 0; LetNest) → LetNest
  | b : List (have x := 0; LetNest) → LetNest
