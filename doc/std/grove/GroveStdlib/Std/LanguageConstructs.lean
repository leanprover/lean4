/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel
-/
import Grove.Framework
import GroveStdlib.Common.Section
import GroveStdlib.Std.LanguageConstructs.Coercions
import GroveStdlib.Std.LanguageConstructs.ComparisonOrderingHashing
import GroveStdlib.Std.LanguageConstructs.Logic
import GroveStdlib.Std.LanguageConstructs.Monads
import GroveStdlib.Std.LanguageConstructs.OperatorsAndNotation
import GroveStdlib.Std.LanguageConstructs.RangesAndIterators
import GroveStdlib.Std.LanguageConstructs.WellFoundedRecursion

open Grove.Framework Widget

namespace GroveStdlib.Std

namespace LanguageConstructs

end LanguageConstructs

def languageConstructs : Section where
  id := "language-constructs"
  title := "Language constructs"
  types := #[]
  subsections := #[
    LanguageConstructs.logic,
    LanguageConstructs.operatorsAndNotation,
    LanguageConstructs.coercions,
    LanguageConstructs.comparisonOrderingHashing,
    LanguageConstructs.monads,
    LanguageConstructs.rangesAndIterators,
    LanguageConstructs.wellFoundedRecursion
  ]

end GroveStdlib.Std
