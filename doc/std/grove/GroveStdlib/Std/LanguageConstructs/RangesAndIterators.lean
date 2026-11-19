/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel
-/
import Std
import Grove.Framework
import GroveStdlib.Common.Section

open Grove.Framework Widget

namespace GroveStdlib.Std.LanguageConstructs

namespace RangesAndIterators

end RangesAndIterators

def rangesAndIterators : Section where
  id := "ranges-and-iterators"
  title := "Ranges and iterators"
  types := #[
    ``ForInStep, ``ForIn, ``ForIn', ``ForM, ``Std.Shrink, ``Std.IterM, ``Std.Iter, ``Std.IterStep,
    ``Std.PlausibleIterStep, ``Std.Iterator, ``Std.Iterator.IsPlausibleStep,
    ``Std.IterM.IsPlausibleStep, ``Std.IterM.Step, ``Std.IterM.IsPlausibleOutput,
    ``Std.IterM.IsPlausibleSuccessorOf, ``Std.IterM.IsPlausibleSkipSuccessorOf,
    ``Std.Iter.IsPlausibleStep, ``Std.IterM.IsPlausibleIndirectOutput,
    ``Std.IterM.IsPlausibleIndirectSuccessorOf, ``Std.Iter.Step, ``Std.Iter.IsPlausibleOutput,
    ``Std.Iter.IsPlausibleSuccessorOf, ``Std.Iter.IsPlausibleIndirectOutput,
    ``Std.Iter.IsPlausibleIndirectSuccessorOf, ``Std.Iter.IsPlausibleSkipSuccessorOf,
    ``Std.Iterators.Finite, ``Std.IterM.TerminationMeasures.Finite,
    ``Std.IterM.TerminationMeasures.Finite.Rel, ``Std.Iterators.Productive,
    ``Std.IterM.TerminationMeasures.Productive, ``Std.IterM.TerminationMeasures.Productive.Rel,
    ``Std.LawfulDeterministicIterator, ``Std.Iterators.FinitenessRelation,
    ``Std.Iterators.FinitenessRelation.Rel, ``Std.Iterators.ProductivenessRelation,
    ``Std.Iterators.ProductivenessRelation.Rel, ``Std.IterM.Partial, ``Std.IterM.Total,
    ``Std.IteratorLoop.rel, ``Std.IteratorLoop.WellFounded, ``Std.IteratorLoop,
    ``Std.LawfulIteratorLoop, ``Std.Iter.Partial, ``Std.Iter.Total, ``Std.Iterators.PostconditionT,
    ``Std.Iterators.PostconditionT.Property, ``Std.Iterators.Types.FilterMap,
    ``Std.Iterators.Types.Map, ``Std.Iterators.Types.FilterMap.PlausibleStep,
    ``Std.IterM.toArray.RecursionRel, ``Std.IterM.IsPlausibleNthOutputStep, ``Std.IteratorAccess,
    ``Std.Legacy.Range, ``Std.ToIterator, ``Std.PRange.UpwardEnumerable,
    ``Std.PRange.UpwardEnumerable.LE, ``Std.PRange.UpwardEnumerable.LT, ``Std.PRange.Least?,
    ``Std.PRange.LawfulUpwardEnumerable, ``Std.PRange.InfinitelyUpwardEnumerable,
    ``Std.PRange.LinearlyUpwardEnumerable, ``Std.PRange.LawfulUpwardEnumerableLE,
    ``Std.PRange.LawfulUpwardEnumerableLT, ``Std.PRange.LawfulUpwardEnumerableLeast?, ``Std.Rcc,
    ``Std.Rco, ``Std.Rci, ``Std.Roc, ``Std.Roo, ``Std.Roi, ``Std.Ric, ``Std.Rio, ``Std.Rii,
    ``Std.Rxc.IsAlwaysFinite, ``Std.Rxo.IsAlwaysFinite, ``Std.Rxi.IsAlwaysFinite,
    ``Std.Rcc.HasRcoIntersection, ``Std.Rcc.LawfulRcoIntersection, ``Std.Rco.HasRcoIntersection,
    ``Std.Rco.LawfulRcoIntersection, ``Std.Rci.HasRcoIntersection, ``Std.Rci.LawfulRcoIntersection,
    ``Std.Roc.HasRcoIntersection, ``Std.Roc.LawfulRcoIntersection, ``Std.Roo.HasRcoIntersection,
    ``Std.Roo.LawfulRcoIntersection, ``Std.Roi.HasRcoIntersection, ``Std.Roi.LawfulRcoIntersection,
    ``Std.Ric.HasRcoIntersection, ``Std.Ric.LawfulRcoIntersection, ``Std.Rio.HasRcoIntersection,
    ``Std.Rio.LawfulRcoIntersection, ``Std.Rxc.HasSize, ``Std.Rxc.LawfulHasSize, ``Std.Rxo.HasSize,
    ``Std.Rxo.LawfulHasSize, ``Std.Rxi.HasSize, ``Std.Rxi.LawfulHasSize, ``Std.ToStream,
    ``Std.Stream, ``Std.Rxc.Iterator, ``Std.Rxo.Iterator, ``Std.Rxi.Iterator,
    ``Std.Iterators.Types.ListIterator, ``Std.Iterators.Types.Take,
    ``Std.Iterators.Types.Take.PlausibleStep, ``Std.Iterators.Types.Append,
    ``Std.Iterators.Types.Append.PlausibleStep, ``Std.Iterators.Types.Flatten,
    ``Std.Iterators.Types.Flatten.IsPlausibleStep, ``Std.Iterators.ULiftT,
    ``Std.Iterators.Types.ULiftIterator, ``Std.Iterators.Types.Attach,
    ``Std.PRange.UpwardEnumerable.Map, ``Std.PRange.UpwardEnumerable.Map.PreservesLE,
    ``Std.PRange.UpwardEnumerable.Map.PreservesLT,
    ``Std.PRange.UpwardEnumerable.Map.PreservesRxcSize,
    ``Std.PRange.UpwardEnumerable.Map.PreservesRxoSize,
    ``Std.PRange.UpwardEnumerable.Map.PreservesRxiSize,
    ``Std.PRange.UpwardEnumerable.Map.PreservesLeast?, ``Std.Iterators.Types.ArrayIterator,
    ``Std.Iterators.Types.Empty, ``Std.Iterators.Types.Empty.PlausibleStep,
    ``Std.Iterators.Types.RepeatIterator, ``Std.Iterators.Types.TakeWhile,
    ``Std.Iterators.Types.TakeWhile.PlausibleStep, ``Std.Iterators.Types.Drop,
    ``Std.Iterators.Types.Drop.PlausibleStep, ``Std.Iterators.Types.DropWhile,
    ``Std.Iterators.Types.DropWhile.PlausibleStep, ``Std.Iterators.Types.StepSizeIterator,
    ``Std.Iterators.Types.Zip, ``Std.Iterators.Types.Zip.PlausibleStep, ``Std.Iterators.HetT,
    ``Std.Iterators.HetT.Property, ``Std.BundledIterM, ``Std.BundledIterM.α,
    ``Std.BundledIterM.Equiv, ``Std.IterM.Equiv, ``Std.Iter.Equiv, ``Std.IterM.QuotStep
  ]

end GroveStdlib.Std.LanguageConstructs