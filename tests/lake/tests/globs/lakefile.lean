import Lake

open Lake DSL

package test

lean_lib TBA where
  globs := `TBA.*

lean_lib Test where
  globs := #[`Test.+]

lean_lib Sorted where
  globs := #[`Sorted.+]
