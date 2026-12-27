module

/-! Exercise borrowed projection chains with shared parents, boxed scalars and retained children. -/

structure Inner where
  xs : Array Nat
  n : Nat
  tag : UInt64

structure Outer where
  inner : Inner
  n : Nat

@[noinline] def make (n : Nat) : Outer := ⟨⟨#[n], n, n.toUInt64⟩, n⟩
@[noinline] def makePair (n : Nat) : UInt64 × Nat := (n.toUInt64, n)
@[noinline] def wrap (x : Outer) : Option Outer := some x
@[noinline] def first (n : Nat) := (make n).inner.xs
@[noinline] def tag (n : Nat) := (make n).inner.tag
@[noinline] def unboxed (n : Nat) := (makePair n).1
@[noinline] def extract (x : Outer) :=
  match wrap x with
  | some y => y.inner.xs
  | none => #[]
@[noinline] def keep (n : Nat) :=
  let x := (make n).inner
  (x.xs, x)

public def main : IO Unit := do
  for n in [0, 1, 2^63, 2^100 + 23] do
    let x := make n
    let ys := (extract x).push 0
    let (zs, child) := keep n
    unless first n == #[n] && tag n == n.toUInt64 && unboxed n == n.toUInt64 &&
        x.inner.xs == #[n] && ys == #[n, 0] && zs == #[n] && child.xs == zs do
      throw <| IO.userError "lost projected field"
