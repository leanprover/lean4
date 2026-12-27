/-!
A nested action `(← e)` may reassign `mut` variables, `return`, `break` or `continue`. Enclosing
control flow (`if`, `match`, `for`, `try`) threads these effects past its join point (#17046).
-/

def straight : Nat := Id.run do
  let mut x := 1
  let _y := (← do x := x + 10; pure x)
  return x

/-- info: 11 -/
#guard_msgs in #eval straight

def inIf (b : Bool) : Nat := Id.run do
  let mut x := 1
  if b then
    let _y := (← do x := x + 10; pure x)
  return x

/-- info: (11, 1) -/
#guard_msgs in #eval (inIf true, inIf false)

example : inIf true = 11 := by decide

def inFor (n : Nat) : Nat := Id.run do
  let mut x := 1
  for i in [0:n] do
    let _y := (← do x := x + i; pure x)
  return x

/-- info: 7 -/
#guard_msgs in #eval inFor 4

def condInFor (n : Nat) : Nat := Id.run do
  let mut x := 0
  for i in [0:n] do
    if (← do x := x + i; pure (Nat.blt 100 x)) then break
  return x

/-- info: 6 -/
#guard_msgs in #eval condInFor 4

def scrutinee (b : Bool) : Nat := Id.run do
  let mut x := 1
  if b then
    match (← do x := x + 10; pure x) with
    | 0 => pure ()
    | _ => pure ()
  return x

/-- info: 11 -/
#guard_msgs in #eval scrutinee true

def bareStatement (b : Bool) : Nat := Id.run do
  let mut x := 1
  if b then
    (← do x := x + 10; pure ())
  return x

/-- info: 11 -/
#guard_msgs in #eval bareStatement true

def reassignRhs (b : Bool) : Nat × Nat := Id.run do
  let mut x := 1
  let mut y := 0
  if b then
    y := (← do x := x + 10; pure 5)
  return (x, y)

/-- info: (11, 5) -/
#guard_msgs in #eval reassignRhs true

def doubleNested (b : Bool) : Nat := Id.run do
  let mut x := 1
  if b then
    let _y := (← do x := (← do x := x + 1; pure x) + 10; pure x)
  return x

/-- info: 12 -/
#guard_msgs in #eval doubleNested true

def inTry : IO Nat := do
  let mut x := 1
  try
    let _y := (← do x := x + 10; pure x)
  catch _ =>
    pure ()
  return x

/-- info: 11 -/
#guard_msgs in #eval inTry

/--
error: A `finally` block cannot reassign the `mut` variable `x`.
-/
#guard_msgs in
def inFinally : IO Nat := do
  let mut x := 1
  try
    pure ()
  finally
    let _y := (← do x := x + 10; pure x)
  return x

def retInFor (xs : List Nat) : Nat := Id.run do
  let mut s := 0
  for i in xs do
    let _ := (← if i == 3 then return 42 else pure 0)
    s := s + i
  return s

/-- info: (42, 3) -/
#guard_msgs in #eval (retInFor [1, 2, 3, 4], retInFor [1, 2])

def breakInFor (xs : List Nat) : Nat := Id.run do
  let mut s := 0
  for i in xs do
    let _ := (← if i == 3 then break else pure 0)
    s := s + i
  return s

/-- info: 3 -/
#guard_msgs in #eval breakInFor [1, 2, 3, 4]

def continueInFor (xs : List Nat) : Nat := Id.run do
  let mut s := 0
  for i in xs do
    let _ := (← if i == 3 then continue else pure 0)
    s := s + i
  return s

/-- info: 7 -/
#guard_msgs in #eval continueInFor [1, 2, 3, 4]
