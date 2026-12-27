module

/-! Exercise field transfers with repeated references, shared parents and unprojected fields. -/

inductive Entry where
  | hit (key value : Array Nat) (extra : String)
  | miss

@[noinline] def wrap (x : Entry) := x
@[noinline] def pair (a b : Array Nat) := (a, b)

@[noinline] def select (x : Entry) :=
  match wrap x with
  | .hit a b _ => (a, b, b)
  | .miss => (#[], #[], #[])

@[noinline] def unpack (a b : Array Nat) :=
  let (l, r) := pair a b
  pair r l

structure Triple where
  a : Array Nat
  b : Array Nat
  c : Array Nat

@[noinline] def triple (a b c : Array Nat) : Triple := ⟨a, b, c⟩
@[noinline] def firstTwo (a b c : Array Nat) :=
  let t := triple a b c
  (t.b, t.a)

public def main : IO Unit := do
  for n in [0, 2^100] do
    let a := #[n]
    let b := #[n + 1]
    let x := Entry.hit a b (toString n)
    let (l, r, s) := select x
    unless l == a && r.push n == #[n + 1, n] && s == b && select x == (a, b, b) do
      throw <| IO.userError "shared fields changed"
    unless select (.hit #[n] #[n+1] (toString n)) == (a, b, b) && select .miss == (#[], #[], #[]) do
      throw <| IO.userError "fresh fields changed"
    unless unpack a b == (b, a) && unpack a a == (a, a) && firstTwo a b #[n+2] == (b, a) do
      throw <| IO.userError "incorrect dynamic field transfer"
