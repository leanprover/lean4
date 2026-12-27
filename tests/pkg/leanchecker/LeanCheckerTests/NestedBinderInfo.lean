/-!
Nested occurrences that differ only in binder information are distinct auxiliary types, so the
exporter must not share their nodes (#17268, #16672).
-/

set_option linter.unusedVariables false

inductive BinderNest where
  | a : List ((x : Nat) → BinderNest) → BinderNest
  | b : List ({x : Nat} → BinderNest) → BinderNest
