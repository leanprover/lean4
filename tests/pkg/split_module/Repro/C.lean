module

public import Repro.B1
public import Repro.B2

example : IsRound .circle := by decide
example : ¬ IsRound .square := by decide
example : @decide (IsSquare .square) (decSquare0 .square) = true := by decide
example : @decide (IsSquare .square) (decSquare1 .square) = true := by decide
example : @decide (IsSquare .circle) (decSquare2 .circle) = false := by decide
