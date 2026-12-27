/-!
Nested occurrences that differ only in `mdata` share one auxiliary type, so an export without
`mdata` replays (#17268).
-/

inductive MdNest : Type
  | a : List (no_index MdNest) → MdNest
  | b : List MdNest → MdNest
