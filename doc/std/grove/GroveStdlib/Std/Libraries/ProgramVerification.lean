/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julia M. Himmel
-/
import Std
import Grove.Framework
import GroveStdlib.Common.Section

open Grove.Framework Widget

namespace GroveStdlib.Std.Libraries

def programVerification : Section where
  id := "program-verification"
  title := "Program verification"
  types := #[
    ``Std.Do.SVal, ``Std.Do.SVal.StateTuple, ``Std.Do.SVal.GetTy, ``Std.Do.SPred,
    ``Std.Do.SPred.entails, ``Std.Do.SPred.bientails, ``Std.Do.PostShape, ``Std.Do.Assertion,
    ``Std.Do.ExceptConds, ``Std.Do.ExceptConds.entails, ``Std.Do.PostCond,
    ``Std.Do.PostCond.entails, ``Std.Do.PredTrans.Monotonic, ``Std.Do.PredTrans.Conjunctive,
    ``Std.Do.PredTrans, ``Std.Do.PredTrans.le, ``Std.Do.WP, ``Std.Do.WPMonad, ``Std.Do.WPSound,
    ``Std.Do.Triple, ``List.Cursor, ``Std.Do.Invariant, ``Std.Do.StringInvariant,
    ``Std.Do.StringSliceInvariant, ``Std.Do.WhileInvariant, ``Std.Do.WhileVariant,
    ``Std.WP.Assertion.NondetFun, ``Std.WP.WP, ``Std.WP.EStackEnd, ``Std.WP.ToEStack,
    ``Std.WP.Triple, ``Std.WP.LawfulWPMonadAttach, ``Std.WP.WP.Frames, ``Std.WP.Invariant,
    ``Std.WP.StringInvariant, ``Std.WP.StringSliceInvariant, ``Std.WP.RepeatInvariant,
    ``Std.WP.WhileInvariant, ``Std.WP.Variant, ``Std.WP.Variant.γ, ``Std.WP.Variant.rel,
    ``Std.WP.EPostSlot, ``Std.WP.WP.IsConjunctive, ``Std.WP.MonadicWP,
    ``Std.WP.MonadicWP.IsLaxDistrib, ``Std.WP.MonadicWP.IsDistrib, ``Std.WP.MonadicWP.IsConjunctive
  ]

end GroveStdlib.Std.Libraries
