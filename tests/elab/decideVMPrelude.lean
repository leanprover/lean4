module
prelude
import Init.Tactics

/-! Check that these forms of `decide` work before `Init.Core` defines the VM hint. -/

example : (1 : Nat) = 1 := by decide
example : (1 : Nat) = 1 := by decide +kernel
example : (1 : Nat) = 1 := by decide -vm
example : (1 : Nat) = 1 := by decide -vm +kernel
