import Repro.B1
import Repro.B2

/-! Importing everything at the private level sees each module's splitter copy. -/

example : @decide (IsSquare .square) (decSquare1 .square) = true := by decide
example : @decide (IsSquare .square) (decSquare2 .square) = true := by decide
