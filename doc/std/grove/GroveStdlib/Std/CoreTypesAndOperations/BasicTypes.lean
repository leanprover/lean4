/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel
-/
import Grove.Framework
import GroveStdlib.Common.Section

open Grove.Framework Widget

namespace GroveStdlib.Std.CoreTypesAndOperations

namespace BasicTypes

end BasicTypes

def basicTypes : Section where
  id := "basic-types"
  title := "Basic types"
  types := #[
    ``PUnit, ``Bool, ``Unit, ``Empty, ``PEmpty, ``Prod, ``PProd, ``MProd, ``Subtype, ``Inhabited,
    ``PLift, ``NonemptyType, ``NonemptyType.type, ``ULift, ``PULift, ``Bool.Reflects, ``Option,
    ``Thunk, ``Sum, ``PSum, ``Sigma, ``PSigma, ``Prod.lexLt, ``Option.lt, ``Option.le,
    ``Option.SomeLtNone.lt, ``Option.SomeLtNone.le, ``Option.Rel, ``Sum.LiftRel, ``Sum.Lex,
    ``Erased, ``TypeName, ``Dynamic
  ]

end GroveStdlib.Std.CoreTypesAndOperations
