module
public import BorrowLib
meta import Lean.Compiler.LCNF.EmitUtil

/-! The caller may borrow a private helper's result only if its worker is visible here. -/

set_option compiler.postponeCompile false

@[noinline] def isLeaf : Tree → Bool
  | .node .. => false
  | .leaf .. => true

public def inspectTree (t : @& Tree) := isLeaf (project t)

public def inspectRight (t : @& Tree) := isLeaf (rightmost t)

run_meta do
  let (_, sigs) ← Lean.Compiler.LCNF.collectUsedDecls #[``inspectRight]
  unless sigs.any (·.name == (``rightmost |>.str "_borrowed").num 0) do
    throwError "expected a borrowed result from the exported loop"
