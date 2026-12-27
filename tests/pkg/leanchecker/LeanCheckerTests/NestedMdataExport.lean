/-!
Like `NestedMdata`, but exported with `--export-mdata` (#17268).
-/

inductive MdNest' : Type
  | a : List (no_index MdNest') → MdNest'
  | b : List MdNest' → MdNest'
