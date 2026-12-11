/-!
Regression test for #17133: the LCNF specialization cache key of a `cases` must not collide with an
application of a user-defined function named `cases`.
-/

@[class] inductive Pair (n : Nat) where
  | a : Pair n
  | b : Pair n

@[noinline, nospecialize]
def cases (_x : Pair 1) (_p1 : Pair 1) (_p2 : Pair 2) : Nat :=
  900

@[specialize, noinline]
def S (f : Unit → Nat) : Nat :=
  f ()

@[noinline, nospecialize]
def runCases (x : Pair 1) : Nat :=
  let p1 : Pair 1 := Pair.a
  let p2 : Pair 2 := Pair.b
  let g : Nat := cases x p1 p2
  S (fun _ => g)

@[noinline, nospecialize]
def runMatch (x : Pair 1) : Nat :=
  let b1 : Nat := 1
  let b2 : Nat := 2
  S (fun _ => match x with
    | Pair.a => b1
    | Pair.b => b2)

def ans : Nat := runMatch Pair.a

theorem ans_eq : ans = 1 := rfl

/-- info: 1 -/
#guard_msgs in
#eval ans
