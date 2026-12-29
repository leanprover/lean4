module
meta import Lean.Compiler.LCNF.EmitUtil

/-! Infer a borrowed result for a read-only projection loop. Keep owned calls for escaping results. -/

set_option compiler.postponeCompile false

public inductive Tree where
  | leaf (key : Nat)
  | node (left right : Tree)

@[noinline] public def first : Tree → Tree
  | .node l _ => first l
  | t => t

public def first._borrowed (n : Nat) : Bool := n == 0

@[noinline] public def lastOrFresh : Tree → Tree
  | .node _ r => r
  | .leaf n => .leaf (n + 1)

@[noinline] public def isLeaf : Tree → Bool
  | .node .. => false
  | .leaf .. => true

public def readFirst (t : @& Tree) := isLeaf (first t)
public def keepFirst (t : @& Tree) := first t
public def inspectMixed (t : @& Tree) := isLeaf (lastOrFresh t)

open Lean Compiler LCNF

run_meta do
  for (user, callee, borrow) in
      [(``readFirst, ``first, true), (``keepFirst, ``first, false), (``inspectMixed, ``lastOrFresh, false)] do
    let (decls, _) ← collectUsedDecls #[user]
    let found := decls.any (·.name == (callee.str "_borrowed").num 0)
    unless found == borrow do throwError "unexpected result ownership in {user}"
