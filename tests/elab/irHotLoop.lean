module
import Init

/-! Stress interpreted branches, tail argument rotation, joins and recursion through closures. -/

inductive Pick where
  | fst | snd | swap | both
  deriving Inhabited

@[noinline] def choose (p : Pick) (x y : Nat) : Nat :=
  let v := match p with
    | .fst => x
    | .snd => y
    | .swap => y + x
    | .both => x + y
  v + 1

@[noinline] def reduce (n : Nat) (x y : UInt64) (f : UInt64 → UInt64) : UInt64 :=
  match n with
  | 0 => x
  | n+1 => reduce n y (f x) f

@[noinline] def nest (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => f 1
  | n+1 => f (nest n f) + n

#eval show IO Unit from do
  for i in [:128] do
    let p := #[Pick.fst, .snd, .swap, .both][i % 4]!
    let expected := if i % 4 == 0 then 8 else if i % 4 == 1 then 12 else 19
    unless choose p 7 11 == expected do throw <| IO.userError "join"
    unless reduce 250 13 29 (· + i.toUInt64) == 13 + 125*i.toUInt64 do
      throw <| IO.userError "permutation"
    unless nest i (· + 1) == i * (i + 1) / 2 + 2 do throw <| IO.userError "recursion"

@[noinline] def selectText (x y : String) (a b : Lean.Name) (n : UInt32) : Nat :=
  if x == y then
    if a == b then 1 else 2
  else if n == 42 then 3 else x.utf8ByteSize

#eval show IO Unit from do
  for i in [:100] do
    let x := "λ" ++ toString i
    let a := Lean.Name.mkSimple x
    unless selectText x ("λ" ++ toString i) a a 1 == 1 &&
        selectText x x a .anonymous 1 == 2 &&
        selectText x "" a a 42 == 3 &&
        selectText x "" a a 0 == 2 + (toString i).utf8ByteSize do
      throw <| IO.userError "scalar primitives"

@[noinline] def rotateArray (n : Nat) (xs : Array String) (s : String) : Array String :=
  match n with
  | 0 => xs
  | n+1 =>
    let t := xs[0]!
    rotateArray n (xs.set! 0 s) t

#eval show IO Unit from do
  let words := #["first", "second"]
  for i in [:100] do
    let r := rotateArray (19 + i) words "third"
    unless r == #[if i % 2 == 0 then "third" else "first", "second"] &&
        words == #["first", "second"] do
      throw <| IO.userError "array alias"
