module
public import Init

/-! Sink captured closures into the only branch that uses them. -/

set_option compiler.postponeCompile false

@[noinline] public def plus (x y : Nat) := x + y
@[noinline] public def runFn (k : Nat → Nat) (n : Nat) := k n
@[noinline] public def runIO (n : Nat) : IO Nat :=
  if n == 0 then throw (IO.userError "zero") else return n+1

public def fallback (x y : Nat) : IO Nat := do
  let f := plus x
  try
    return ← runIO y
  catch _ =>
    return runFn f y

public def split (x y : Nat) (b : Bool) : Nat :=
  let f := plus x
  if x == 0 then runFn f y else if b then y else runFn f 30

public def difficult (x y : Nat) : IO Nat := do
  let f := plus x
  let z ← runIO y
  if z == x then return z
  return runFn f z

public def main : IO Unit := do
  for i in [:40] do
    let x := 2^100 + i
    unless (← fallback x i) == (if i == 0 then x else i + 1) &&
        (← difficult x (i+1)) == x+i+2 && (← difficult (i+2) (i+1)) == i+2 &&
        split x i false == x+30 && split x i true == i && split 0 x true == x do
      throw <| IO.userError "wrong captured argument"
  let caught ← try
    discard <| difficult 7 0
    pure false
  catch _ => pure true
  unless caught do throw <| IO.userError "dropped an error"
