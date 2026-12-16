/-!
`let (x : T) := v` parses as `let this (x : T) := v`. If `x` is a local variable, elaboration
rejects the declaration and suggests `let x : T := v`.
-/

/--
error: This declaration declares a local function `this` with parameter `x`, and `x` in its body refers to the outer local variable `x`.

Hint: Remove the parentheses to declare the local variable `x`:
  (̵x : Nat)̵
-/
#guard_msgs in
def addOne (x : Nat) : Nat :=
  let (x : Nat) := x + 1
  x

/--
error: This declaration declares a local function `this` with parameter `x`, and `x` in its body refers to the outer local variable `x`.

Hint: Remove the parentheses to declare the local variable `x`:
  (̵x : Nat)̵
-/
#guard_msgs in
def haveOne (x : Nat) : Nat :=
  have (x : Nat) := x + 1
  x

/--
error: This declaration declares a local function `this` with parameter `x`, and `x` in its body refers to the outer local variable `x`.

Hint: Remove the parentheses to declare the local variable `x`:
  (̵x : Nat)̵
-/
#guard_msgs in
def doOne (x : Nat) : Id Nat := do
  let (x : Nat) := x + 1
  return x

/--
error: This declaration declares a local function `this` with parameter `x`, and `x` in its body refers to the outer local variable `x`.

Hint: Remove the parentheses to declare the local variable `x`:
  (̵x : Nat)̵
-/
#guard_msgs in
example (x : Nat) : x + 1 = x + 1 := by
  have (x : Nat) := Nat.le_refl x

/-! Fresh binder names, named functions, type ascriptions and patterns are unaffected. -/

example : (∀ n : Nat, n ≤ n) := by
  have (n : Nat) := Nat.le_refl n
  exact this

def namedFn (x : Nat) : Nat :=
  let f (x : Nat) := x + 1
  f x

def withResultType (x : Nat) : Nat :=
  have (x : Nat) : Nat := x + 1
  this x

example (x : Nat) : Nat :=
  let x : Nat := x + 1
  x

example (x : Nat) : Nat :=
  let (x) := x + 1
  x

example (x : Nat) : Nat :=
  let (x, y) := (x, 2)
  x + y
