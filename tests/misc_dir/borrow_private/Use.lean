module
public import BorrowLib

/-! The caller may borrow a private helper's result only if its worker is visible here. -/

@[noinline] def isLeaf : Tree → Bool
  | .node .. => false
  | .leaf .. => true

public def inspectTree (t : @& Tree) := isLeaf (project t)
