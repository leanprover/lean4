/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julia M. Himmel
-/
import Grove.Framework
import GroveStdlib.Common.Section

open Grove.Framework Widget

namespace GroveStdlib.Std.LanguageConstructs

def wellFoundedRecursion : Section where
  id := "well-founded-recursion"
  title := "Well-founded recursion"
  types := #[
    ``SizeOf, ``InvImage, ``Acc, ``WellFounded, ``WellFoundedRelation, ``WellFoundedRelation.rel,
    ``WellFounded.FixGraph, ``Prod.Lex, ``Prod.RProd, ``PSigma.Lex, ``PSigma.lexNdep,
    ``PSigma.RevLex, ``PSigma.SkipLeft
  ]

end GroveStdlib.Std.LanguageConstructs
