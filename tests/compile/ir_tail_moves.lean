module

/-! Test direct tail moves, including repeated sources and reads from a slot about to change. -/

@[noinline] private def keep {α : Type} (x : α) (n : Nat) (a b c : α) : α × α × α :=
  match n with
  | 0 => (a, b, c)
  | k+1 => keep x k b c x

@[noinline] private def reverseShift (x : String) (n : Nat) (a b c : String) :
    String × String × String :=
  match n with
  | 0 => (a, b, c)
  | k+1 => reverseShift x k x a b

@[noinline] private def update (s : String) (u : UInt64) (k : Nat) (a b c : UInt64) :
    String × UInt64 × UInt64 × UInt64 :=
  match k with
  | 0 => (s, a, b, c)
  | k+1 => update s u k c c (u+c)

@[noinline] private def dropToZero (x : String) : Nat → String
  | 0 => x
  | n+1 => dropToZero x n

@[noinline] private def count (step : UInt64) (n : Nat) (acc : UInt64) : UInt64 :=
  match n with
  | 0 => acc
  | n+1 => count step n (acc + step)

public def main (args : List String) : IO Unit := do
  let s := toString args.length
  for k in [:256] do
    unless dropToZero s k == s && count 7 k 13 == 13 + 7 * k.toUInt64 do
      throw <| IO.userError "wrong short tail arguments"
    let a := keep s k "a" "b" "c"
    let b := reverseShift s k "a" "b" "c"
    let expected := #[("a", "b", "c"), ("b", "c", s), ("c", s, s), (s, s, s)]
    let backwards := #[("a", "b", "c"), (s, "a", "b"), (s, s, "a"), (s, s, s)]
    unless a == expected[min k 3]! && b == backwards[min k 3]! do
      throw <| IO.userError "overlap in tail arguments"
    let r := update s 3 (k+1) 8 9 10
    let v := 10 + 3*k.toUInt64
    unless r == (s, v, v, v+3) do throw <| IO.userError "wrong scalar arguments"
