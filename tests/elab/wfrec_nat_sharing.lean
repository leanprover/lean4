module

/-!
Kernel reduction of well-founded recursion on a tree with repeated subtrees.
The same subtree can be reached with different proofs that the measure decreases.
-/

inductive Tree where
  | leaf (b : Bool)
  | fork (l r : Tree)
  | node (ts : List Tree)

mutual
def Tree.any : Tree → Bool
  | .leaf b => b
  | .fork l r => l.any || r.any
  | .node ts => anyTrees ts
termination_by t => sizeOf t

def anyTrees : List Tree → Bool
  | [] => false
  | t :: ts => t.any || anyTrees ts
termination_by ts => sizeOf ts
end

def tree : Nat → Tree
  | 0 => .node [.leaf false]
  | n + 1 => .fork (tree n) (tree n)

set_option maxHeartbeats 500 in
example : (tree 15).any = false := by decide +kernel

example : (Tree.node [tree 3, .leaf true]).any = true := by decide +kernel
