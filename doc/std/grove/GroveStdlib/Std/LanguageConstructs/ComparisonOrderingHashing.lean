/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel
-/
import Grove.Framework
import GroveStdlib.Common.Section

open Grove.Framework Widget

namespace GroveStdlib.Std.LanguageConstructs

namespace ComparisonOrderingHashing

end ComparisonOrderingHashing

def comparisonOrderingHashing : Section where
  id := "comparison-ordering-hashing"
  title := "Comparison, ordering, hashing"
  types := #[
    ``BEq, ``LE, ``LE.le, ``LT, ``LT.lt, ``GE.ge, ``GT.gt, ``DecidableLT, ``DecidableLE, ``Max,
    ``Min, ``Hashable, ``ReflBEq, ``LawfulBEq, ``Std.IsPreorder, ``Std.IsPartialOrder,
    ``Std.IsLinearPreorder, ``Std.IsLinearOrder, ``Std.LawfulOrderLT, ``Std.LawfulOrderBEq,
    ``Std.MinEqOr, ``Std.LawfulOrderInf, ``Std.LawfulOrderMin, ``Std.LawfulOrderLeftLeaningMin,
    ``Std.MaxEqOr, ``Std.LawfulOrderSup, ``Std.LawfulOrderMax, ``Std.LawfulOrderLeftLeaningMax,
    ``PartialEquivBEq, ``EquivBEq, ``Ordering, ``Ord, ``Std.LawfulOrderOrd, ``Std.LawfulOrderCmp,
    ``Std.ReflCmp, ``Std.ReflOrd, ``Std.OrientedCmp, ``Std.OrientedOrd, ``Std.TransCmp,
    ``Std.TransOrd, ``Std.LawfulEqCmp, ``Std.LawfulEqOrd, ``Std.LawfulBEqCmp, ``Std.LawfulBEqOrd,
    ``Std.PreorderPackage, ``Std.Packages.PreorderOfLEArgs, ``Std.PartialOrderPackage,
    ``Std.Packages.PartialOrderOfLEArgs, ``Std.LinearPreorderPackage,
    ``Std.Packages.LinearPreorderOfLEArgs, ``Std.LinearOrderPackage,
    ``Std.Packages.LinearOrderOfLEArgs, ``Std.Packages.LinearPreorderOfOrdArgs,
    ``Std.Packages.LinearOrderOfOrdArgs, ``LawfulHashable
  ]

end GroveStdlib.Std.LanguageConstructs