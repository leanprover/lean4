/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julia M. Himmel
-/
import Grove.Framework
import GroveStdlib.Common.Section

open Grove.Framework Widget

namespace GroveStdlib.Std.LanguageConstructs

def coercions : Section where
  id := "coercions"
  title := "Coercions"
  types := #[
    ``Coe, ``CoeTC, ``CoeOut, ``CoeOTC, ``CoeHead, ``CoeHTC, ``CoeTail, ``CoeHTCT, ``CoeDep, ``CoeT,
    ``CoeFun, ``CoeSort, ``NatCast, ``IntCast
  ]

end GroveStdlib.Std.LanguageConstructs
