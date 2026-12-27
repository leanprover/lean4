module

/-! Check that projection loops borrow only while the enclosing object keeps the result alive. -/

inductive Tree where
  | leaf (key : Array Nat)
  | node (left right : Tree)

@[noinline] def first : Tree → Tree
  | .node l _ => first l
  | t => t

@[noinline] def getKey : Tree → Array Nat
  | .leaf a => a
  | .node .. => #[]

@[noinline] def size (t : @& Tree) := (getKey (first t)).size
@[noinline] def keepKey (t : @& Tree) := getKey (first t)
@[noinline] def keepBoth (t : Tree) := (t, first t)
@[noinline] def indirect (f : Tree → Tree) (t : Tree) := getKey (f t)

public def main : IO Unit := do
  let mut t := Tree.leaf #[2^95]
  for i in [:500] do t := .node t (.leaf #[i])
  let (tree, leaf) := keepBoth t
  unless size t == 1 && keepKey tree == #[2^95] && size leaf == 1 do
    throw <| IO.userError "invalid borrowed result"
  let xs := (keepKey tree).push 5
  unless xs == #[2^95, 5] && indirect first t == #[2^95] && keepKey leaf == #[2^95] do
    throw <| IO.userError "retained result was mutated"
