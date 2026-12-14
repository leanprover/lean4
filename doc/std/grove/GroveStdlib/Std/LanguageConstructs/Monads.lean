/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel
-/
import Grove.Framework
import GroveStdlib.Common.Section

open Grove.Framework Widget

namespace GroveStdlib.Std.LanguageConstructs

namespace Monads

end Monads

def monads : Section where
  id := "monads"
  title := "Monads"
  types := #[
    ``Bind, ``Pure, ``Functor, ``Seq, ``SeqLeft, ``SeqRight, ``Applicative, ``Monad, ``MonadLift,
    ``MonadLiftT, ``MonadEval, ``MonadEvalT, ``MonadFunctor, ``MonadFunctorT, ``Except,
    ``MonadExceptOf, ``MonadExcept, ``ReaderT, ``MonadReaderOf, ``MonadReader, ``MonadWithReaderOf,
    ``MonadWithReader, ``MonadStateOf, ``MonadState, ``EStateM.Result, ``EStateM,
    ``EStateM.Backtrackable, ``Alternative, ``ToBool, ``MonadControl, ``MonadControl.stM,
    ``MonadControlT, ``MonadControlT.stM, ``MonadAttach, ``MonadAttach.CanReturn,
    ``WeaklyLawfulMonadAttach, ``LawfulMonadAttach, ``Id, ``ExceptT, ``MonadFinally, ``OptionT,
    ``StateT, ``StateM, ``ReaderM, ``StateRefT', ``LawfulFunctor, ``LawfulApplicative,
    ``LawfulMonad, ``LawfulMonadLift, ``LawfulMonadLiftT, ``ExceptCpsT, ``StateCpsT
  ]

end GroveStdlib.Std.LanguageConstructs