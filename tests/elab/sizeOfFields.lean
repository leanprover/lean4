module

/-!
Check size computations for ordinary, dependent and recursive fields. Generated
arithmetic should use standard Nat instances even when local instances override them.
-/

structure Field where
  n : Nat

local instance : SizeOf Field where
  sizeOf f := f.n

structure Record (α : Type u) where
  a : α
  b : Field
  c : Fin b.n

/--
info: Record.mk.sizeOf_spec.{u} {α : Type u} [SizeOf α] (a : α) (b : Field) (c : Fin b.n) :
  sizeOf { a := a, b := b, c := c } = 1 + sizeOf a + sizeOf b + sizeOf c
-/
#guard_msgs in
#check Record.mk.sizeOf_spec

example [SizeOf α] (a : α) (b : Field) (c : Fin b.n) :
    sizeOf (Record.mk a b c) = 1 + sizeOf a + b.n + sizeOf c := rfl

inductive Tree where
  | leaf (x : Field)
  | node (l : Tree) (r : Unit → Tree) (f : Nat → Tree)

example (l : Tree) (r : Unit → Tree) (f : Nat → Tree) :
    sizeOf (Tree.node l r f) = 1 + sizeOf l + sizeOf (r ()) := rfl

public inductive Indexed (α : Type u) : Nat → Type u where
  | mk (n : Nat) (a : α) (f : Nat → α) : Indexed α (n+1)

example [SizeOf α] (n : Nat) (a : α) (f : Nat → α) :
    sizeOf (Indexed.mk n a f) = 1 + sizeOf n + sizeOf a :=
  Indexed.mk.sizeOf_spec n a f

section
local instance : OfNat Nat 1 := ⟨0⟩
local instance : HAdd Nat Nat Nat := ⟨Nat.mul⟩

structure WithLocalArithmetic where
  x : Field

inductive Nested where
  | node (children : List Nested)
end

example (x : Field) : sizeOf (WithLocalArithmetic.mk x) = 1 + x.n := rfl

example (x : Field) : sizeOf (WithLocalArithmetic.mk x) = 1 + sizeOf x :=
  WithLocalArithmetic.mk.sizeOf_spec x

example (xs : List Nested) : sizeOf (Nested.node xs) = 1 + sizeOf xs :=
  Nested.node.sizeOf_spec xs
