/-!
An `until` clause belongs to the `repeat` whose column is at most the column of `until`.
-/

def g : Nat := Id.run do
  let mut outer := 0
  let mut total := 0
  repeat
    outer := outer + 1
    repeat
      total := total + 1
      if total % 2 == 0 then break
  until outer ≥ 3
  return total

/-- info: 6 -/
#guard_msgs in
#eval g

def h : Nat × Nat := Id.run do
  let mut outer := 0
  let mut total := 0
  repeat
    outer := outer + 1
    let mut inner := 0
    repeat
      inner := inner + 1
      total := total + 1
    until inner ≥ 2
  until outer ≥ 3
  return (outer, total)

/-- info: (3, 6) -/
#guard_msgs in
#eval h

def k : Nat := Id.run do
  let mut i := 0
  repeat i := i + 1 until i ≥ 4
  return i

/-- info: 4 -/
#guard_msgs in
#eval k
