module
import Lean
import all Lean.Kernel.Nbe.Basic
meta import Lean.Kernel.Nbe.Machine
meta import Lean.Kernel.Nbe.Spec
meta import Lean.Kernel.Nbe

/-!
Test sharing of recursive calls on repeated subtrees. The fuel bound permits a traversal
of the distinct subtrees. Check that the key distinguishes the captured predicates.
-/

open Lean Elab Command

inductive Tree where
  | leaf (n : Nat)
  | node (l r : Tree)

def Tree.has (k : Nat) : Tree → Bool
  | .leaf n => n == k
  | .node l r => l.has k || r.has k
termination_by structural t => t

def Tree.hasWF (k : Nat) : Tree → Bool
  | .leaf n => n == k
  | .node l r => l.hasWF k || r.hasWF k
termination_by t => sizeOf t

def tree : Tree := by_elab
  let mut t := mkApp (mkConst ``Tree.leaf) (mkNatLit 0)
  for _ in [:13] do
    t := mkApp2 (mkConst ``Tree.node) t t
  return t

def structural := !tree.has 1 && tree.has 0
def wellFounded := !tree.hasWF 1 && tree.hasWF 0

run_meta do
  let env := (← getEnv).toKernelEnv
  for n in [``structural, ``wellFounded] do
    let r := Kernel.Nbe.evalBool env (mkConst n) 100000
    let m := Kernel.Nbe.Machine.evalBool env (mkConst n) 100000
    unless r == .true && m == r do
      throwError "expected true for {n}, got {r} and {m}"

open Kernel.Nbe.Machine in
run_meta do
  let leaf := mkApp (mkConst ``Tree.leaf) (mkNatLit 0)
  let mut t := leaf
  for _ in [:6] do
    t := mkApp2 (mkConst ``Tree.node) t t
  unless treeArg 1 t == treeArg 2 t do throwError "missed closed subtree"
  let openTerm := mkApp2 (mkConst ``Tree.node) t (mkBVar 0)
  for _ in [:6] do
    t := mkApp2 (mkConst ``Tree.node) t t
  -- The open term and the DAG exceeding the node budget must keep their binding ids.
  for e in [openTerm, t] do
    unless treeArg 1 e == treeArg 1 e && treeArg 1 e != treeArg 2 e do
      throwError "expected a binding key"
