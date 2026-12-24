import Std
import Lean.Elab.Tactic.Grind.LintExceptions

/-! Check Array namespace: -/

-- `Array.count_singleton` is reasonable at 22.
#guard_msgs in
#grind_lint inspect (min := 22) Array.count_singleton

-- `Array.back_singleton` is reasonable at 23.
#guard_msgs in
#grind_lint inspect (min := 20) Array.back_singleton

#guard_msgs in
#grind_lint check (min := 20) in Array
