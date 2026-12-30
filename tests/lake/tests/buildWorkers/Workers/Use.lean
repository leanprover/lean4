import Workers.Basic
import Workers.State

/-! Runs the initializer of an import and prints a message, for the build worker test. -/

#eval show IO Unit from do
  counter.modify (· + double 1)
  IO.println s!"counter {← counter.get}"
