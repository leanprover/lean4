import Lean

/-!
Regression test for #17519: `deriving` handlers must use the constructors of the right type, even if
the current namespace contains another type with the same name.
-/

open Lean (ToJson FromJson)

structure S where
  x : Nat

inductive I where
  | a (x : Nat)
  | b (i : I)

inductive E where
  | a | b

namespace N

structure S where
  x : Nat
  y : Nat

inductive I where
  | a (x y : Nat)
  | b

inductive E where
  | a | b | c
  deriving DecidableEq

deriving instance BEq, DecidableEq, Ord, Repr, ToJson, FromJson for _root_.S, _root_.I, _root_.E

end N

/-! In the namespace `M`, the name `M.I.a` means `M.M.I.a`. -/

namespace M

inductive M.I where
  | a (x y : Nat)
  | b

inductive I where
  | a (x : Nat)
  | b (i : I)
  deriving BEq, DecidableEq, Ord, Repr, ToJson, FromJson

end M
