module

/-! A public inline wrapper exports a call to a private projection loop. -/

public inductive Tree where
  | leaf (key : Nat)
  | node (left right : Tree)

@[noinline] private def leftmost : Tree → Tree
  | .node l _ => leftmost l
  | t => t

@[inline] public def project (t : @& Tree) := leftmost t

@[noinline] public def rightmost : Tree → Tree
  | .node _ r => rightmost r
  | t => t
