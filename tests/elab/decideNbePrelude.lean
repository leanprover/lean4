module
prelude
import Init.Tactics

/-! Ordinary `decide` must also work before `Init.Core` defines the NbE hint. -/

example : (1 : Nat) = 1 := by decide
