module

/-! Check tree rotations and unchanged subtrees with shared operands and large sizes. -/

public inductive Tree where
  | node (weight : Nat) (left right : Tree)
  | leaf
  deriving BEq

@[noinline] public def balance (l r : Tree) : Tree :=
  match l, r with
  | .node n a b, .node m c d =>
    if 3 * n < m then
      match c with
      | .node k x y => .node k (.node n l x) (.node m y d)
      | .leaf => .node n l d
    else if 3 * m < n then
      match b with
      | .node k x y => .node k (.node n a x) (.node m y r)
      | .leaf => .node m a r
    else .node (1 + n + m) l r
  | .leaf, _ => r
  | _, .leaf => l

public def main : IO Unit := do
  let x := Tree.node 1 .leaf .leaf
  for n in [0, 1, 4, 5, 2^64, 2^96] do
    for m in [0, 1, 2, 3, 4, 2^70, 2^96] do
      let l := Tree.node n .leaf x
      let r := Tree.node m x .leaf
      let expected := if 3*n < m then Tree.node 1 (.node n l .leaf) (.node m .leaf .leaf)
        else if 3*m < n then .node 1 (.node n .leaf .leaf) (.node m .leaf r)
        else .node (1+n+m) l r
      unless balance l r == expected && balance l l == .node (1+n+n) l l &&
          balance r .leaf == r && balance .leaf l == l do
        throw <| IO.userError "unexpected tree"
