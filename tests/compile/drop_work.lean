module

/-! Release a deep constructor chain, reused subtrees and arrays with shared siblings. -/

inductive Tree where
  | tip (n : Nat)
  | left (v : Tree)
  | node (l r : Tree)
  | many (l m r : Tree)
  | forest (vs : Array Tree)

@[noinline] def makeTree (n : Nat) (s : Tree) : Tree :=
  match n with
  | 0 => s
  | k+1 => makeTree k (.node (.left (.tip k)) s)

@[noinline] def mixed (xs : Array Tree) (a : Tree) : Tree :=
  .forest (xs.push (.many a (.node a (.tip 0)) (.left a)))

@[noinline] def force (tree : @& Tree) : Bool :=
  match tree with
  | .tip _ => true
  | _ => false

public def main (args : List String) : IO Unit := do
  let n := (args.head?.bind String.toNat?).getD 100000
  let xs := makeTree n (.tip 0)
  for i in [:6] do
    if force (mixed #[xs, xs] (makeTree (n+i) xs)) then throw <| IO.userError "unexpected tip"
  if force xs then throw <| IO.userError "lost shared tree"
