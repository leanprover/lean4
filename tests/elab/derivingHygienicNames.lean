/-!
# `deriving` handlers for types with hygienic names

This test ensures that `deriving` handlers do not fail for a type whose name comes from a macro. The
instance then gets a fresh name too, so the handlers cannot find it by making its name again
(#17528).
-/

macro "hidden" : command =>
  `(structure Hidden where
      x : Nat
    deriving BEq, DecidableEq, Hashable, Inhabited, Ord, Repr)

hidden
