module
import Init

/-! Test tail calls that permute overlapping boxed and unboxed parameters. -/

@[noinline] def permute (n : Nat) (x y z : String) (a b : UInt64) (c d : Float)
    (p q : Float32) (f : String → String) : String × UInt64 × Float × Float32 :=
  match n with
  | 0 => (f (x ++ y ++ z), a, c, p)
  | n+1 => permute n z x y b a d c q p f

@[noinline] def rotate {α : Type} (n : Nat) (x y z : α) : α :=
  match n with
  | 0 => x
  | n+1 => rotate n y z x

public def main : IO Unit := do
  for i in [1, 10000, 100001] do
    let a := toString i
    let (s, u, v, w) := permute i a "x" "y" 5 17 2.25 9.5 3.5 0.5 (· ++ "!")
    let expected := match i % 3 with
      | 0 => a ++ "xy!"
      | 1 => "y" ++ a ++ "x!"
      | _ => "xy" ++ a ++ "!"
    let even := i % 2 == 0
    unless s == expected && u == (if even then 5 else 17) &&
        v == (if even then 2.25 else 9.5) && w == (if even then 3.5 else 0.5) do
      throw <| IO.userError "mixed arguments"
    unless rotate i a "x" "y" == #[a, "x", "y"][i % 3]! do
      throw <| IO.userError "borrowed arguments"
