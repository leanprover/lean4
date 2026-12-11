/-!
Regression test for #16612: the `constructorNameAsVariable` linter must not fail when a binder's
type is expensive to reduce at default transparency.
-/

set_option linter.constructorNameAsVariable true

/-- A proposition whose weak head normal form needs `2 ^ n`. -/
def Big (n : Nat) : Prop := if 2 ^ n = 0 then True else False

theorem linted (_h : Big (2 ^ 32)) : True := trivial

inductive Color where
  | red | green

/-- The linter still sees through reducible definitions. -/
abbrev Color' := Color

/--
warning: Local variable 'red' resembles constructor 'Color.red' - write '.red' (with a dot) or 'Color.red' to use the constructor.

Note: This linter can be disabled with `set_option linter.constructorNameAsVariable false`
-/
#guard_msgs in
def f : Color' → Nat
  | red => 0
