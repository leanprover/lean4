module

/-! Exercise a projected field at a guarded reset with shared parents and aliased fields. -/

inductive Node where
  | entries (es : Array Nat)
  | collision (ks vs : Array Nat)
  deriving BEq

@[noinline] def replace (x : Node) (h : USize) (v : Nat) : Node :=
  match x with
  | .entries es =>
    let j := (h &&& 31).toNat
    .entries (es.modify j fun a => a + v)
  | .collision .. => x

@[noinline] def twice (p : Array Nat × Array Nat) (i : Nat) :=
  if i < p.2.size then (p.2, p.2.modify i (· + 2)) else p

public def main : IO Unit := do
  for i in [:128] do
    let a := #[i, 2^64+i]
    let x := Node.entries a
    let y := Node.collision a a
    let j := i % 4
    let expected := a.modify j (· + 1)
    unless replace x j.toUSize 1 == .entries expected && x == .entries a &&
        replace y j.toUSize 1 == y && replace (.entries #[i]) 0 1 == .entries #[i+1] do
      throw <| IO.userError "incorrect array update"
    let p := (a,a)
    unless twice p j == (a, a.modify j (· + 2)) && p.1 == p.2 do
      throw <| IO.userError "incorrect field transfer"
