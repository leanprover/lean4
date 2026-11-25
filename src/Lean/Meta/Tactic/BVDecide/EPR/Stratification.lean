/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
module
prelude
public import Lean.Meta.Tactic.BVDecide.EPR.Basic
import Lean.Util.SCC

/-!
This module provides a stratification check for an EPR problem. It checks that the functions and
constants involved in the problem can only ever be combined to a finite amount of ground terms.
-/

namespace Lean.Meta.Tactic.BVDecide.EPR

/--
The sort dependency graph with sorts as nodes and functions between sorts as edges. For n-ary
functions each argument makes one edge from the argument to the result sort.
-/
structure SortGraph where
  /--
  Edges of the graph, annotated with the function(s) responsible for this edge.
  -/
  edges : Std.HashMap (SortId × SortId) (Std.HashSet Expr) := {}
  /--
  For each node the nodes it points to.
  -/
  successors : Std.HashMap SortId (Array SortId) := {}

def SortGraph.ofProblem (problem : EprProblem) : SortGraph := Id.run do
  let mut graph : SortGraph := {}
  for (f, info) in problem.funInfo do
    for arg in info.argumentSorts do
      let edge := (arg, info.resultSort)
      match graph.edges[edge]? with
      | some funs =>
        unless funs.contains f do
          -- likely harmless non-linearity
          graph := { graph with edges := graph.edges.insert edge (funs.insert f) }
      | none =>
        graph := { graph with
          edges := graph.edges.insert edge {f}
          successors := graph.successors.alter arg fun
            | some succs => some (succs.push info.resultSort)
            | none => some #[info.resultSort]
        }
  return graph

/--
The problem can generate an infinite amount of terms iff the sort graph is cyclic. We can quickly
identify whether it has one or more cycles by computing the SCCs.
-/
def SortGraph.cyclicComponents (graph : SortGraph) (sorts : Array SortId) :
    Array (Array SortId) :=
  let sccs := SCC.scc sorts.toList (graph.successors.getD · #[] |>.toList)
  sccs.toArray.filterMap fun
    | [sort] => if graph.edges.contains (sort, sort) then some #[sort] else none
    | scc => some (scc.toArray.qsort (·.idx < ·.idx))

/--
Collect all functions that participate in making `component` strongly connected.
-/
def SortGraph.funsWithin (graph : SortGraph) (component : Array SortId) : Array Expr := Id.run do
  let mut funs : Std.HashSet Expr := {}
  let component := Std.HashSet.ofArray component
  for ((src, dst), edgeFuns) in graph.edges do
    if component.contains src && component.contains dst then
      for f in edgeFuns do
        funs := funs.insert f
  return funs.toArray.qsort Expr.lt

def EprProblem.facts (problem : EprProblem) : Array Normalize.Hyp :=
  problem.groundFacts ++ problem.quantifiedFacts.map (·.hyp)

def EprProblem.sortIds (problem : EprProblem) : Array SortId :=
  problem.sortInfo.keys.toArray.qsort (·.idx < ·.idx)

/--
Throws an error describing the cycles between sorts if `problem` is not stratified.
-/
public def EprProblem.checkStratified (problem : EprProblem) : MetaM Unit := do
  let graph := SortGraph.ofProblem problem
  let components := graph.cyclicComponents problem.sortIds
  if components.isEmpty then return
  let sort (s : SortId) := (s.idx, problem.sortInfo[s]!.type)
  let mut msg := m!"EPR problem is not stratified"
  for component in components do
    msg := msg ++ m!"\nfunctions form a cycle between the sorts {component.map sort}:"
    for f in graph.funsWithin component do
      let info := problem.funInfo[f]!
      let uses := problem.facts.filter fun fact => (fact.type.find? (· == f)).isSome
      msg := msg ++ indentD
        m!"{f} over {info.argumentSorts.map sort} to {sort info.resultSort} in {uses}"
  throwError msg

end Lean.Meta.Tactic.BVDecide.EPR
