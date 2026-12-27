module
prelude
import Init.Tactics

/-! Check that these forms of `decide` work before `Init.Core` defines the NbE hint. -/

example : (1 : Nat) = 1 := by decide
example : (1 : Nat) = 1 := by decide -nbe
example : (1 : Nat) = 1 := by decide -nbe +kernel
