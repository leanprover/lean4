module
import Init

/-! Exercise multiple branches reaching nested join points and a shared outer continuation. -/

@[noinline] def route (a b : Option String) (c : Bool) (n : Nat) : String := Id.run do
  let x ← match a with
    | none => pure "none"
    | some x => do
      let y ← match b with
        | none => pure "!"
        | some s => if c then pure (s ++ s) else pure s
      pure (x ++ y)
  let suffix := if c then "?" else "."
  return (x ++ suffix ++ toString n)

#eval show IO Unit from do
  for i in [:1024] do
    let s := toString i
    unless route none none true i == "none?" ++ s &&
        route (some s) none false i == s ++ "!." ++ s &&
        route (some "x") (some s) true i == "x" ++ s ++ s ++ "?" ++ s &&
        route (some "x") (some s) false i == "x" ++ s ++ "." ++ s do
      throw <| IO.userError "wrong branch"
