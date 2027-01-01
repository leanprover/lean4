module

/-! Test constructor forwarding across a change of type parameters, permutations and repeated fields. -/

private inductive Reply (α : Type) where
  | value (v : α)
  | error (x y : String)
  | other (x y : String)
  deriving BEq

@[noinline] private def transform (r : Reply Nat) : Reply Bool :=
  match r with
  | .value n => .value (n < 3)
  | .error x y => .error x y
  | .other x y => .other y x

@[noinline] private def duplicate (r : Reply Nat) : Reply Unit :=
  match r with
  | .value _ => .value ()
  | .error x _ => .error x x
  | .other x y => .error x y

@[noinline] private def fromAction (readIt : IO Nat) : IO Bool := do
  return (← readIt) < 17

public def main (args : List String) : IO Unit := do
  for n in [:128] do
    let s := toString (args.length+n)
    let t := s ++ "."
    let r := Reply.error (α := Nat) s t
    unless transform r == .error s t && duplicate r == .error s s do
      throw <| IO.userError "mismatched fields"
    unless transform (.other s t) == .other t s && duplicate (.other s t) == .error s t do
      throw <| IO.userError "incorrect permutation or tag"
    unless transform (.value n) == .value (n < 3) && (← fromAction (pure n)) == (n < 17) do
      throw <| IO.userError "incorrect success"
    let msg ← try
      discard <| fromAction (throw <| IO.userError s)
      pure ""
    catch e => pure e.toString
    unless msg == s do throw <| IO.userError "incorrect failure"
