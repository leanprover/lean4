/-
Copyright (c) 2025 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import Lean.Meta.Tactic.Grind.Types
public section
namespace Lean.Meta.Grind.Order

/-!
Solver for preorders, partial orders, linear orders, and support for offsets.
-/

abbrev NodeId := Nat

inductive CnstrKind where
  | le | lt
  deriving Inhabited

/--
A constraint of the form `u ≤ v + k` (`u < v + k` if `strict := true`)
Remark: If the order does not support offsets, then `k` is zero.
`h? := some h` if the Lean expression is not definitionally equal to the constraint,
but provably equal with proof `h`.
-/
structure Cnstr (α : Type) where
  kind   : CnstrKind
  u      : α
  v      : α
  k      : Int := 0
  /-- Denotation of this constraint as an expression. -/
  e      : Expr
  /--
  If `h? := some h`, then `h` is proof for that the expression associated with this constraint
  is equal to `e`. Recall that the input constraints are normalized. For example, given `x y : Int`,
  `x ≤ y` is internally represented as `x ≤ y + 0`
  -/
  h?     : Option Expr := none
  deriving Inhabited

structure Weight where
  k : Int := 0
  strict := false
  deriving Inhabited

/-- Auxiliary structure used for proof extraction.  -/
structure ProofInfo where
  w      : NodeId
  k      : Weight
  proof  : Expr
  deriving Inhabited

/--
Auxiliary inductive type for representing constraints and equalities
that should be propagated to core.
Recall that we cannot compute proofs until the short-distance
data-structures have been fully updated when a new edge is inserted.
Thus, we store the information to be propagated into a list.
See field `propagate` in `State`.
-/
inductive ToPropagate where
  | eqTrue (c : Cnstr NodeId) (e : Expr) (u v : NodeId) (k' : Weight)
  | eqFalse (c : Cnstr NodeId) (e : Expr) (u v : NodeId) (k' : Weight)
  | eq (u v : NodeId)
  deriving Inhabited

/--
Per-goal solver state of an order structure. The instances and the canonical `≤`/`<`
functions live in `Sym.Arith.Order` (see `Sym.Arith.classifyOrder?`); `id` is the index
of that record, and `structs` in `State` is indexed by the same ids.
-/
structure Struct where
  id                 : Nat
  /-- Mapping from `NodeId` to the `Expr` represented by the node. -/
  nodes              : PArray Expr := {}
  /-- Mapping from `Expr` to a node representing it. -/
  nodeMap            : PHashMap ExprPtr NodeId := {}
  /-- Mapping from `Expr` representing inequalities to constraints. -/
  cnstrs             : PHashMap ExprPtr (Cnstr NodeId) := {}
  /--
  Mapping from pairs `(u, v)` to a list of constraints on `u` and `v`.
  We use this mapping to implement exhaustive constraint propagation.
  -/
  cnstrsOf           : PHashMap (NodeId × NodeId) (List (Cnstr NodeId × Expr)) := {}
  /--
  `cnstrPeers[u]` contains the nodes `v` such that `cnstrsOf` has an entry for `(u, v)` or `(v, u)`.
  -/
  cnstrPeers         : PArray (List NodeId) := {}
  /--
  The node of the numeral `0`, if the structure is a ring and the node has been created.
  A constraint with a numeral on one side, e.g., `x ≤ 5`, is an edge to or from this node.
  Thus, every pair of terms with numeric bounds is connected by a path through it.
  The tables `sources`, `targets`, and `proofs` do not store these paths: they only contain the
  shortest paths that do not have `zero?` as an intermediate node. The shortest path from `u` to
  `v` is the one in the tables or the concatenation of the ones from `u` to `zero?` and from
  `zero?` to `v`. See `getDist?`.
  -/
  zero?              : Option NodeId := none
  /--
  Mapping from `k` to the nodes `u` such that the shortest paths from `u` to `zero?` and
  from `zero?` to `u` have weights `k` and `-k`. That is, `u = k`.
  We use this mapping to propagate equalities between nodes that are equal to the same numeral.
  -/
  fixed              : PHashMap Int (List NodeId) := {}
  /--
  For each node with id `u`, `sources[u]` contains
  pairs `(v, k)` s.t. there is a path from `v` to `u` with weight `k`.
  -/
  sources            : PArray (PHashMap NodeId Weight) := {}
  /--
  For each node with id `u`, `targets[u]` contains
  pairs `(v, k)` s.t. there is a path from `u` to `v` with weight `k`.
  -/
  targets            : PArray (PHashMap NodeId Weight) := {}
  /--
  Proof reconstruction information. For each node with id `u`, `proofs[u]` contains
  pairs `(v, { w, proof })` s.t. there is a path from `u` to `v`, and
  `w` is the penultimate node in the path, and `proof` is the justification for
  the last edge.
  -/
  proofs             : PArray (PHashMap NodeId ProofInfo) := {}
  /-- Truth values and equalities to propagate to core. -/
  propagate          : List ToPropagate := []
  deriving Inhabited

/-- Entry/Value for the map `termMap` in `State` -/
structure TermMapEntry where
  e : Expr
  h : Expr
  α : Expr
deriving Inhabited

/-- State for all order types detected by `grind`. -/
structure State where
  /-- Order structures detected. -/
  structs : Array Struct := {}
  /--
  Mapping from types to its "structure id". We cache failures using `none`.
  `typeIdOf[type]` is `some id`, then `id < structs.size`. -/
  typeIdOf : PHashMap ExprPtr (Option Nat) := {}
  /-- Mapping from expressions/terms to their structure ids. -/
  exprToStructId : PHashMap ExprPtr Nat := {}
  /--
  Mapping from terms/constraints that have been mapped into `Ring`s before being internalized.
  Example: given `x y : Nat`, `x ≤ y + 1` is mapped to `Int.ofNat x ≤ Int.ofNat y + 1`, and proof
  of equivalence.
  -/
  termMap    : PHashMap ExprPtr TermMapEntry := {}
  /-- `termMap` inverse -/
  termMapInv : PHashMap ExprPtr (Expr × Expr) := {}
  deriving Inhabited

builtin_initialize orderExt : SolverExtension State ← registerSolverExtension (return {})

def get' : GoalM State := do
  orderExt.getState

@[inline] def modify' (f : State → State) : GoalM Unit := do
  orderExt.modifyState f

end Lean.Meta.Grind.Order
