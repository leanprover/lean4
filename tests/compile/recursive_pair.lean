module

/-! Test recursive pair results on early exits, repeated projections, and shared heap fields. -/

inductive Tree where
  | leaf (n : Nat)
  | node (l r : Tree)

@[noinline] def visit (t : Tree) (s : Array Nat) : Bool × Array Nat :=
  match t with
  | .leaf n => (n != 0, s.push n)
  | .node l r =>
    let p := visit l s
    if p.1 then visit r p.2 else p

@[noinline] def gather (t : Tree) (s : Array Nat) : Array Nat × Array Nat :=
  match t with
  | .leaf n => (s.push n, s)
  | .node l r =>
    let p := gather l s
    let q := gather r p.1
    (q.1, p.2 ++ q.2)

@[noinline] def duplicate (t : Tree) (s : Array Nat) : Array Nat × Array Nat :=
  match t with
  | .leaf n =>
    let xs := s.push n
    (xs, xs)
  | .node l r =>
    let p := duplicate l s
    if p.1.size > 10 then p else duplicate r p.2

@[noinline] def swap (t : Tree) (xs ys : Array Nat) : Array Nat × Array Nat :=
  match t with
  | .leaf n => (xs.push n, ys.push (n + 1))
  | .node l r =>
    let p := swap l xs ys
    swap r p.2 p.1

@[noinline, nospecialize] def run (f : Tree → Array Nat → Bool × Array Nat) (t : Tree)
    (xs : Array Nat) := f t xs

public def main : IO Unit := do
  for n in [7, 2^128] do
    let xs := #[n]
    let t := Tree.node (.node (.leaf n) (.leaf (n + 1))) (.leaf (n + 2))
    unless visit t xs == (true, #[n, n, n+1, n+2]) do
      throw <| IO.userError "recursive result"
    let early := Tree.node (.node (.leaf n) (.leaf 0)) t
    unless run visit early xs == (false, #[n, n, 0]) do
      throw <| IO.userError "early return"
    unless gather t xs == (#[n, n, n+1, n+2], #[n, n, n, n, n, n+1]) do
      throw <| IO.userError "shared fields"
    let vals := #[n, n, n+1, n+2]
    unless duplicate t xs == (vals, vals) do
      throw <| IO.userError "aliased fields"
    unless swap t xs #[] == (#[n, n, n+2, n+2], #[n+1, n+1, n+3]) do
      throw <| IO.userError "transferred fields"
