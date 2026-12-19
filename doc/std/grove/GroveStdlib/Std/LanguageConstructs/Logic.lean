/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julia M. Himmel
-/
import Grove.Framework
import GroveStdlib.Common.Section

open Grove.Framework Widget

namespace GroveStdlib.Std.LanguageConstructs

def logic : Section where
  id := "logic"
  title := "Logic"
  types := #[
    ``Eq, ``HEq, ``True, ``False, ``Not, ``And, ``Or, ``Nonempty, ``Decidable, ``DecidablePred,
    ``DecidableRel, ``DecidableEq, ``Trans, ``Iff, ``Exists, ``Ne, ``Subsingleton, ``Equivalence,
    ``emptyRelation, ``Subrelation, ``Relation.TransGen, ``Setoid, ``Setoid.Rel, ``Quotient, ``Squash,
    ``Std.Refl, ``Std.Antisymm, ``Std.Asymm, ``Std.Symm, ``Std.Total, ``Std.Irrefl,
    ``Std.Trichotomous, ``Function.Injective, ``Function.Surjective, ``Function.LeftInverse,
    ``Function.HasLeftInverse, ``Function.RightInverse, ``Function.HasRightInverse
  ]

end GroveStdlib.Std.LanguageConstructs
