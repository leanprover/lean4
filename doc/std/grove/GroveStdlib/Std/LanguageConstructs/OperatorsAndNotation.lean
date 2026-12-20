/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julia M. Himmel
-/
import Grove.Framework
import GroveStdlib.Common.Section

open Grove.Framework Widget

namespace GroveStdlib.Std.LanguageConstructs

def operatorsAndNotation : Section where
  id := "operators-and-notation"
  title := "Operators and notation"
  types := #[
    ``OfNat, ``HAdd, ``HSub, ``HMul, ``HDiv, ``HMod, ``HPow, ``HSMul, ``HAppend, ``HOrElse,
    ``HAndThen, ``HAnd, ``HXor, ``HOr, ``HShiftLeft, ``HShiftRight, ``Zero, ``One, ``Add, ``Sub,
    ``Mul, ``Neg, ``Div, ``Inv, ``Mod, ``Dvd, ``Dvd.dvd, ``Pow, ``NatPow, ``HomogeneousPow, ``SMul,
    ``Append, ``OrElse, ``AndThen, ``AndOp, ``XorOp, ``OrOp, ``Complement, ``ShiftLeft,
    ``ShiftRight, ``Membership, ``Membership.mem, ``HasEquiv, ``HasEquiv.Equiv, ``HasSubset,
    ``HasSubset.Subset, ``HasSSubset, ``HasSSubset.SSubset, ``Superset, ``SSuperset, ``Union,
    ``Inter, ``SDiff, ``EmptyCollection, ``Insert, ``Singleton, ``LawfulSingleton, ``Sep,
    ``Std.Associative, ``Std.Commutative, ``Std.IdempotentOp, ``Std.LeftIdentity,
    ``Std.LawfulLeftIdentity, ``Std.RightIdentity, ``Std.LawfulRightIdentity, ``Std.Identity,
    ``Std.LawfulIdentity, ``Std.LawfulCommIdentity, ``GetElem, ``GetElem?, ``LawfulGetElem,
    ``OfScientific
  ]

end GroveStdlib.Std.LanguageConstructs
