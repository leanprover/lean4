/-!
Tests that a sort-polymorphic enum-like inductive elaborates (issue #14904).

Such types only eliminate into `Prop`, so the auxiliary constructions that turn a value into data
(`.ctorIdx`, `.noConfusion`, the `SizeOf` instance) must be skipped.
-/

inductive Bool2 : Sort u where
  | true
  | false

/-- info: @Bool2.rec : ∀ {motive : Bool2 → Prop}, motive Bool2.true → motive Bool2.false → ∀ (t : Bool2), motive t -/
#guard_msgs in
#check @Bool2.rec

/-- error: Unknown constant `Bool2.ctorIdx` -/
#guard_msgs in
#check @Bool2.ctorIdx

/-- error: Unknown constant `Bool2.noConfusion` -/
#guard_msgs in
#check @Bool2.noConfusion

/-- error: Unknown constant `Bool2._sizeOf_1` -/
#guard_msgs in
#check @Bool2._sizeOf_1

example : Bool2.true = Bool2.true := rfl
example (x : Bool2) : True := by cases x <;> trivial

-- The same holds for single-constructor sort-polymorphic types.
inductive Unit2 : Sort u where
  | unit

/-- error: Unknown constant `Unit2.ctorIdx` -/
#guard_msgs in
#check @Unit2.ctorIdx

/-- error: Unknown constant `Unit2.noConfusion` -/
#guard_msgs in
#check @Unit2.noConfusion

/-- error: Unknown constant `Unit2._sizeOf_1` -/
#guard_msgs in
#check @Unit2._sizeOf_1
