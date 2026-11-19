/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julia M. Himmel
-/
import Std
import Lean.AutoDecl
import Lean.Linter.Deprecated
import GroveStdlib.Common.Section

open Grove.Framework Widget
open Lean Meta

namespace GroveStdlib.Std.TypeCoverage

/--
Types from `Init` and `Std` that are not part of the standard library: elaborator, compiler and
runtime infrastructure as well as the implementations of tactics.
-/
def notStandardLibrary : Array Lean.Name := #[
  -- elaborator and compiler gadgets
  ``optParam, ``outParam, ``semiOutParam, ``autoParam, ``noConfusionTypeEnum,
  -- `do` notation
  ``DoResultPRBC, ``DoResultPR, ``DoResultBC, ``DoResultSBC, ``EarlyReturnT, ``BreakT, ``ContinueT,
  -- runtime
  ``NonScalar, ``PNonScalar,
  -- `ShareCommon`
  ``ShareCommon.Object, ``ShareCommon.StateFactoryImpl, ``ShareCommon.StateFactoryImpl.Map,
  ``ShareCommon.StateFactoryImpl.Set, ``ShareCommon.StateFactory, ``ShareCommon.StateFactoryBuilder,
  ``ShareCommon.StateFactoryBuilder.Map, ``ShareCommon.StateFactoryBuilder.Set, ``ShareCommon.State,
  ``MonadShareCommon, ``ShareCommonT, ``ShareCommonM,
  -- `bv_decide`
  ``Std.Sat.AIG.Fanin, ``Std.Sat.AIG.Decl, ``Std.Sat.AIG.Cache.WF, ``Std.Sat.AIG.Cache,
  ``Std.Sat.AIG.CacheHit, ``Std.Sat.AIG.IsDAG, ``Std.Sat.AIG, ``Std.Sat.AIG.Mem, ``Std.Sat.AIG.Ref,
  ``Std.Sat.AIG.BinaryInput, ``Std.Sat.AIG.TernaryInput, ``Std.Sat.AIG.Entrypoint,
  ``Std.Sat.AIG.RefVec, ``Std.Sat.AIG.RefVecEntry, ``Std.Sat.AIG.ShiftTarget,
  ``Std.Sat.AIG.ArbitraryShiftTarget, ``Std.Sat.AIG.ExtendTarget, ``Std.Sat.AIG.UnsatAt,
  ``Std.Sat.AIG.Entrypoint.Unsat, ``Std.Sat.AIG.IsPrefix, ``Std.Sat.AIG.ExtendingEntrypoint,
  ``Std.Sat.AIG.ExtendingRefVecEntry, ``Std.Sat.AIG.LawfulOperator, ``Std.Sat.Literal,
  ``Std.Sat.CNF.Clause, ``Std.Sat.CNF, ``Std.Sat.CNF.Clause.VarMem, ``Std.Sat.CNF.Mem,
  ``Std.Sat.CNF.VarMem, ``Std.Sat.CNF.Clause.Sat, ``Std.Sat.CNF.Clause.Unsat, ``Std.Sat.CNF.Sat,
  ``Std.Sat.CNF.Unsat, ``Std.Sat.CNF.Entails, ``Std.Sat.CNF.EntailsClause, ``Std.Sat.CNF.BiEntails,
  ``Std.Sat.CNF.IsNegationOf, ``Std.Sat.AIG.toCNF.Cache.Inv, ``Std.Sat.AIG.toCNF.Cache,
  ``Std.Sat.AIG.toCNF.State.Inv, ``Std.Sat.AIG.toCNF.State, ``Std.Sat.AIG.RelabelNat.State.Inv1,
  ``Std.Sat.AIG.RelabelNat.State.Inv2, ``Std.Sat.AIG.RelabelNat.State, ``Std.Sat.AIG.BinaryRefVec,
  ``Std.Sat.AIG.LawfulVecOperator, ``Std.Sat.AIG.RefVec.LawfulMapOperator,
  ``Std.Sat.AIG.RefVec.MapTarget, ``Std.Sat.AIG.RefVec.LawfulZipOperator,
  ``Std.Sat.AIG.RefVec.IfInput,
  ``Std.Tactic.BVDecide.Gate, ``Std.Tactic.BVDecide.BoolExpr, ``Std.Tactic.BVDecide.BoolExpr.Sat,
  ``Std.Tactic.BVDecide.BoolExpr.Unsat, ``Std.Tactic.BVDecide.BVBit, ``Std.Tactic.BVDecide.BVBinOp,
  ``Std.Tactic.BVDecide.BVUnOp, ``Std.Tactic.BVDecide.BVExpr,
  ``Std.Tactic.BVDecide.BVExpr.PackedBitVec, ``Std.Tactic.BVDecide.BVExpr.Assignment,
  ``Std.Tactic.BVDecide.BVBinPred, ``Std.Tactic.BVDecide.BVPred,
  ``Std.Tactic.BVDecide.BVPred.ExprPair, ``Std.Tactic.BVDecide.BVLogicalExpr,
  ``Std.Tactic.BVDecide.BVLogicalExpr.Sat, ``Std.Tactic.BVDecide.BVLogicalExpr.Unsat,
  ``Std.Tactic.BVDecide.BVPred.GetLsbDTarget, ``Std.Tactic.BVDecide.BVExpr.bitblast.BVVar,
  ``Std.Tactic.BVDecide.BVExpr.bitblast.TwoPowShiftTarget,
  ``Std.Tactic.BVDecide.BVExpr.bitblast.AppendTarget,
  ``Std.Tactic.BVDecide.BVExpr.bitblast.ReplicateTarget,
  ``Std.Tactic.BVDecide.BVExpr.bitblast.ExtractTarget,
  ``Std.Tactic.BVDecide.BVExpr.bitblast.FullAdderInput,
  ``Std.Tactic.BVDecide.BVExpr.bitblast.FullAdderOutput,
  ``Std.Tactic.BVDecide.BVExpr.bitblast.blastShiftLeft.TwoPowShiftTarget,
  ``Std.Tactic.BVDecide.BVExpr.bitblast.OverflowInput,
  ``Std.Tactic.BVDecide.BVExpr.bitblast.blastUdiv.ShiftConcatInput,
  ``Std.Tactic.BVDecide.BVExpr.bitblast.blastUdiv.BlastDivSubtractShiftOutput,
  ``Std.Tactic.BVDecide.BVExpr.bitblast.blastUdiv.BlastUdivOutput,
  ``Std.Tactic.BVDecide.BVExpr.bitblast.ExtractAndExtendBitTarget,
  ``Std.Tactic.BVDecide.BVExpr.bitblast.blastExtractAndExtendTarget,
  ``Std.Tactic.BVDecide.BVExpr.bitblast.blastCpopLayerTarget,
  ``Std.Tactic.BVDecide.BVExpr.bitblast.blastCpopTreeTarget, ``Std.Tactic.BVDecide.BVExpr.Cache.Key,
  ``Std.Tactic.BVDecide.BVExpr.Cache, ``Std.Tactic.BVDecide.BVExpr.WithCache,
  ``Std.Tactic.BVDecide.BVExpr.Return, ``Std.Tactic.BVDecide.Return,
  ``Std.Tactic.BVDecide.BVExpr.Cache.Inv, ``Std.Tactic.BVDecide.LRAT.Action,
  ``Std.Tactic.BVDecide.LRAT.IntAction,
  -- `mvcgen` and the `Std.Do` proof mode
  ``Std.Tactic.Do.MGoalEntails, ``Std.Tactic.Do.MGoalHypMarker, ``Std.Do.SPred.Tactic.tautological,
  ``Std.Do.SPred.Tactic.PropAsSPredTautology, ``Std.Do.SPred.Tactic.IsPure,
  ``Std.Do.SPred.Tactic.IsAnd, ``Std.Do.SPred.Tactic.SimpAnd, ``Std.Do.SPred.Tactic.HasFrame
]

/--
Types from `Init` and `Std` that ought to be part of the standard library, but are due for a full
redesign before they are properly part of it.
-/
def dueForRedesign : Array Lean.Name := #[
  -- random numbers
  ``RandomGen, ``StdGen
]

/--
Types from `Init` and `Std` that are implementation details and should live in a `Lean` or
`Internal` namespace.
-/
def shouldBeRenamed : Array Lean.Name := #[
  -- UTF-8 decoding
  ``ByteArray.utf8DecodeChar?.FirstByte,
  -- bitblasting of `BitVec` division
  ``BitVec.DivModState, ``BitVec.DivModArgs, ``BitVec.DivModState.Lawful,
  ``BitVec.DivModState.Poised,
  -- iterator termination proofs
  ``Std.IteratorLoop.WithWF, ``Std.Iterators.Types.Take.Rel, ``Std.Iterators.Types.Append.Rel,
  ``Std.Iterators.Types.Append.ProductiveRel, ``Std.Iterators.Types.Zip.Rel₁,
  ``Std.Iterators.Types.Zip.Rel₂, ``Std.Iterators.Types.Zip.Rel₃,
  -- implementation of `ST`
  ``Void,
  -- state of synchronization primitives
  ``Std.Notify.Consumer, ``Std.Notify.State, ``Std.CancellationToken.Consumer,
  ``Std.CancellationToken.State, ``Std.CancellationContext.State
]

/-- A list of types that do not need to be covered by a section. -/
structure ExceptionList where
  types : Array Lean.Name
  title : String
  /-- Completes the sentence "`T` is an exception because ...". -/
  reason : String

def exceptionLists : Array ExceptionList := #[
  { types := notStandardLibrary
    title := "Types from `Init` and `Std` that are not part of the standard library"
    reason := "it is not part of the standard library" },
  { types := dueForRedesign
    title := "Types from `Init` and `Std` that are due for a full redesign before they are " ++
      "properly part of the standard library"
    reason := "it is due for a full redesign before it is properly part of the standard library" },
  { types := shouldBeRenamed
    title := "Types from `Init` and `Std` that should be moved into a `Lean` or `Internal` namespace"
    reason := "it should be moved into a `Lean` or `Internal` namespace" }
]

/--
Whether `n` is a type from `Init` or `Std` that must be covered by some section: an inductive type or
a definition whose type has the form `∀ ..., Sort u`, excluding auxiliary, private and deprecated
declarations as well as declarations with a `Lean` or `Internal` name component.
-/
def needsCoverage (n : Name) (ci : ConstantInfo) : MetaM Bool := do
  unless ci matches .inductInfo .. | .defnInfo .. do return false
  if n.isInternalDetail then return false
  if n.components.any (fun c => c == `Lean || c == `Internal) then return false
  let env ← getEnv
  let some idx := env.getModuleIdxFor? n | return false
  let root := env.header.moduleNames[idx.toNat]!.getRoot
  unless root == `Init || root == `Std do return false
  if ← isAutoDeclOrPrivate_Internal n then return false
  if Linter.isDeprecated env n then return false
  if ci matches .defnInfo .. then
    forallTelescopeReducing ci.type fun _ body => return (← whnf body).isSort
  else
    return true

def typeCoverage (sections : Array Section) : Assertion where
  widgetId := "all-types-covered"
  title := "All types are covered"
  description := "Every type from `Init` and `Std` without a `Lean` or `Internal` name component should be covered by a section or listed as an exception."
  check := do
    let mut covering : Std.HashMap Name (Array String) := ∅
    for (n, sectionId) in sections.flatMap Section.coveredTypes do
      covering := covering.alter n fun ids? => some ((ids?.getD #[]).push sectionId)
    let mut exceptions : Std.HashMap Name (Array String) := ∅
    for list in exceptionLists do
      for n in list.types do
        exceptions := exceptions.alter n fun reasons? => some ((reasons?.getD #[]).push list.reason)
    let mut types := #[]
    for (n, ci) in (← getEnv).constants.map₁ do
      if ← needsCoverage n ci then
        types := types.push n
    types := types.qsort Name.lt
    let mut results : Array Assertion.Result := #[]
    for n in types do
      let description := s!"`{n}` should be covered by a section or listed as an exception."
      results := results.push <| match covering[n]?, exceptions[n]? with
        | some ids, none =>
          .success n.toString description s!"`{n}` is covered in {sectionList ids}."
        | none, some #[reason] =>
          .success n.toString description s!"`{n}` is an exception because {reason}."
        | none, some _ =>
          .failure n.toString description s!"`{n}` is listed in more than one exception list."
        | some ids, some _ =>
          .failure n.toString description
            s!"`{n}` is covered in {sectionList ids}, but it is also listed as an exception."
        | none, none =>
          .failure n.toString description s!"`{n}` is not covered by any section."
    -- Catch stale entries, for example after a type has been renamed or deprecated.
    let needed := Std.HashSet.ofArray types
    let declared := (covering.keys ++ exceptions.keys).toArray.qsort Name.lt
    for n in declared do
      unless needed.contains n do
        results := results.push <| .failure n.toString
          s!"`{n}` should only be listed if it is a type that needs to be covered."
          s!"`{n}` is listed, but it is not a type from `Init` or `Std` that needs to be covered."
    return results
where
  sectionList (ids : Array String) : String :=
    let list := ", ".intercalate (ids.toList.map (s!"`{·}`"))
    if ids.size == 1 then s!"section {list}" else s!"sections {list}"

def exceptionsText : Text where
  id := "type-coverage-exceptions"
  content := Grove.Markdown.render <| exceptionLists.toList.flatMap fun list =>
    [.text s!"{list.title}:", .text <| ", ".intercalate (list.types.toList.map (s!"`{·}`"))]

/-- The section containing the type coverage assertion for the given sections. -/
def typeCoverageSection (sections : Array Section) : Section where
  id := "type-coverage"
  title := "Type coverage"
  types := #[]
  content := #[.text exceptionsText, .assertion (typeCoverage sections)]

end GroveStdlib.Std.TypeCoverage
