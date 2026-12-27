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
Problems that are not stratified can be repaired by dropping the facts that mention some of the
functions on the cycles.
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
public def EprProblem.checkStratified (problem : EprProblem) : MetaM (Except MessageData Unit) := do
  let graph := SortGraph.ofProblem problem
  let components := graph.cyclicComponents problem.sortIds
  if components.isEmpty then return .ok ()
  let sort (s : SortId) := (s.idx, problem.sortInfo[s]!.type)
  let mut msg := m!"EPR problem is not stratified"
  for component in components do
    msg := msg ++ m!"\nfunctions form a cycle between the sorts {component.map sort}:"
    for f in graph.funsWithin component do
      let info := problem.funInfo[f]!
      let uses := problem.facts.filter fun fact => (fact.type.find? (· == f)).isSome
      msg := msg ++ indentD
        m!"{f} over {info.argumentSorts.map sort} to {sort info.resultSort} in {uses}"
  return .error msg

/--
Orders `sorts` with the Eades–Lin–Smyth heuristic, such that the edges that point backwards have a
small total weight.
-/
def elsOrder (sorts : Array SortId) (weight : SortId → SortId → Nat) : Array SortId := Id.run do
  let mut remaining := sorts
  let mut front := #[]
  let mut back := #[]
  while !remaining.isEmpty do
    let outWeight (s : SortId) : Nat :=
      remaining.foldl (init := 0) fun acc t => if t == s then acc else acc + weight s t
    let inWeight (s : SortId) : Nat :=
      remaining.foldl (init := 0) fun acc t => if t == s then acc else acc + weight t s
    if let some sink := remaining.find? (outWeight · == 0) then
      back := back.push sink
      remaining := remaining.erase sink
    else if let some source := remaining.find? (inWeight · == 0) then
      front := front.push source
      remaining := remaining.erase source
    else
      let delta (s : SortId) : Int := (outWeight s : Int) - (inWeight s : Int)
      let best := remaining.foldl (init := remaining.iter.first?.get!) fun best s =>
        if delta s > delta best then s else best
      front := front.push best
      remaining := remaining.erase best
  return front ++ back.reverse

/--
Makes `problem` stratified by dropping facts.
Returns the stratified problem and the dropped facts.
-/
public def EprProblem.stratify (problem : EprProblem) :
    MetaM (EprProblem × Array Normalize.Hyp) := do
  if (SortGraph.ofProblem problem).cyclicComponents problem.sortIds |>.isEmpty then
    return (problem, #[])
  -- We cut all self loops eagerly as they *must* be cut to get an acylic problem.
  let mut cuts : Std.HashSet Expr := problem.funInfo.fold (init := {}) fun acc f info =>
    if info.argumentSorts.contains info.resultSort then acc.insert f else acc

  let graph := SortGraph.ofProblem { problem with funInfo := problem.funInfo.filter fun f _ => !cuts.contains f }
  let components := graph.cyclicComponents problem.sortIds
  let facts := problem.facts.filter fun fact => !mentionsAny fact cuts
  let mut weights : Std.HashMap (SortId × SortId) Nat := {}
  for (edge, funs) in graph.edges do
    -- TODO: think about smarter heuristics, e.g. avoiding dropping the goal fact
    weights := weights.insert edge (facts.countP fun fact => mentionsAny fact funs)

  /-
  The idea of the repair is that for each cyclic component we heuristically define a total order on
  its nodes. Then every edge that directly runs against this total order is cut.
  -/
  for component in components do
    let order := elsOrder component fun src dst => weights.getD (src, dst) 0
    let orderMap := Std.HashMap.ofArray <| order.mapIdx fun idx elem => (elem, idx)
    for ((src, dst), funs) in graph.edges do
      if component.contains src && component.contains dst && orderMap[src]! >= orderMap[dst]! then
        for f in funs do
          cuts := cuts.insert f

  -- fix the problem by filtering all facts that mention the cut functions
  let keep (fact : Normalize.Hyp) : Bool := !mentionsAny fact cuts
  let groundFacts := problem.groundFacts.filter keep
  let quantifiedFacts := problem.quantifiedFacts.filter (keep ·.hyp)
  let funInfo := problem.funInfo.filter fun f _ =>
    groundFacts.any (mentionsAny · {f}) || quantifiedFacts.any (mentionsAny ·.hyp {f})
  let dropped := problem.facts.filter (!keep ·)
  trace[Meta.Tactic.bv.epr] m!"Cutting functions {cuts.toArray.qsort Expr.lt} to stratify the problem"
  for fact in dropped do
    trace[Meta.Tactic.bv.epr] m!"Discarding fact to stratify the problem: {fact.type}"
  let problem := { problem with groundFacts, quantifiedFacts, funInfo }
  assert! (← problem.checkStratified).isOk
  return (problem, dropped)
where
  mentionsAny (fact : Normalize.Hyp) (fs : Std.HashSet Expr) : Bool :=
    (fact.type.find? fs.contains).isSome

end Lean.Meta.Tactic.BVDecide.EPR
