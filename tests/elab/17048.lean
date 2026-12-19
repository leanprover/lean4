set_option linter.unusedVariables false

/-!
Every `do` binder that names a `mut` variable is rejected, because the `do` elaborator would write
the binder's value back into the `mut` variable.
-/

/-- error: mutable variable `x` cannot be shadowed -/
#guard_msgs in
def inIf (c : Bool) : Nat := Id.run do
  let mut x := 1
  if c then
    let rec x : Nat := 100
    pure ()
  else
    x := 2
  return x

/-- error: mutable variable `x` cannot be shadowed -/
#guard_msgs in
def inFor (xs : List Nat) : Nat := Id.run do
  let mut x := 0
  for v in xs do
    if v == 0 then
      let rec x : Nat := 1000
      continue
    x := x + v
  return x

/-- error: mutable variable `x` cannot be shadowed -/
#guard_msgs in
example : Nat := Id.run do
  let mut x := 1
  let rec f : Nat := 1, x : Nat := 2
  return x

/-- error: mutable variable `x` cannot be shadowed -/
#guard_msgs in
example : Nat := Id.run do
  let mut x := 1
  let rec x : Nat → Nat
    | _ => 3
  return x

def withInjected [Monad m] (x : α) (k : α → m β) : m β := k x
def withInjected₂ [Monad m] (x : α) (k : α → α → m β) : m β := k x x
def withInst [Monad m] (k : [Inhabited Nat] → m β) : m β := k

/-- error: mutable variable `x` cannot be shadowed -/
#guard_msgs in
def fwd (c : Bool) : Nat := Id.run do
  let mut x := 1
  withInjected 7 (fun x => do← if c then x := 50)
  return x

/-- error: mutable variable `x` cannot be shadowed -/
#guard_msgs in
example : Nat := Id.run do
  let mut x := 1
  withInjected 7 (fun (x : Nat) => do← pure ())
  return x

/-- error: mutable variable `x` cannot be shadowed -/
#guard_msgs in
example : Nat := Id.run do
  let mut x := 1
  withInjected₂ 7 (fun (y x : Nat) => do← pure ())
  return x

/-- error: mutable variable `x` cannot be shadowed -/
#guard_msgs in
example : Nat := Id.run do
  let mut x := 1
  withInjected₂ 7 (fun _ (x) => do← pure ())
  return x

/-- error: mutable variable `x` cannot be shadowed -/
#guard_msgs in
example : Nat := Id.run do
  let mut x := 1
  withInst (fun [x : Inhabited Nat] => do← pure ())
  return x

/-- error: mutable variable `h` cannot be shadowed -/
#guard_msgs in
example (c : Bool) : Nat := Id.run do
  let mut h := 1
  if h : c then pure () else pure ()
  return h

/-- error: mutable variable `h` cannot be shadowed -/
#guard_msgs in
example (c : Bool) : Nat := Id.run do
  let mut h := 1
  if false then pure () else if h : c then pure ()
  return h

/-- error: mutable variable `h` cannot be shadowed -/
#guard_msgs in
example (n : Nat) : Nat := Id.run do
  let mut h := 1
  let mut i := n
  while h : 0 < i do
    i := i - 1
  return h

/-- error: mutable variable `h` cannot be shadowed -/
#guard_msgs in
example (o : Option Nat) : Nat := Id.run do
  let mut h := 1
  match h : o with
  | _ => pure ()
  return h

/-- error: mutable variable `h` cannot be shadowed -/
#guard_msgs in
example (o : Option Nat) : Nat := Id.run do
  let mut h := 1
  match (dependent := true) h : o with
  | _ => return h

/-- error: mutable variable `h` cannot be shadowed -/
#guard_msgs in
example (xs : List Nat) : Nat := Id.run do
  let mut h := 1
  for h : v in xs do pure ()
  return h

/-- error: mutable variable `h` cannot be shadowed -/
#guard_msgs in
example : Nat := Id.run do
  let mut h := 1
  let (eq := h) y := 5
  return h

/-- error: mutable variable `h` cannot be shadowed -/
#guard_msgs in
example : Nat := Id.run do
  let mut h := 1
  have (eq := h) y := 5
  return h

/-- error: mutable variable `h` cannot be shadowed -/
#guard_msgs in
example (p : Nat × Nat) : Nat := Id.run do
  let mut h := 1
  let (eq := h) (a, b) := p
  return h

/-- error: mutable variable `h` cannot be shadowed -/
#guard_msgs in
example (o : Option Nat) : Nat := Id.run do
  let mut h := 1
  let (eq := h) some y := o | return 0
  return h

/-!
Binders with other names leave the `mut` variable unchanged.
-/

def inIf' (c : Bool) : Nat := Id.run do
  let mut x := 1
  if c then
    let rec y : Nat := 100
    pure ()
  else
    x := 2
  return x

def fwd' (c : Bool) : Nat := Id.run do
  let mut x := 1
  withInjected 7 (fun y => do← if c then x := y)
  return x

def withDite (c : Bool) : Nat := Id.run do
  let mut x := 1
  if h : c then x := 2
  return x

#guard (inIf' true, inIf' false) == (1, 2)
#guard (fwd' true, fwd' false) == (7, 1)
#guard (withDite true, withDite false) == (2, 1)
