/-! # Test for the `Hashable` deriving handler -/

/-! Basic test for a structure -/

structure Foo where
  name : String
  val : List Nat
  lower : Nat := List.length val
  inv : val.length >= lower
  flag : Bool
deriving Hashable

/-- info: 4129879147272974006 -/
#guard_msgs in
#eval
  hash <| { name := "Joe", val := (List.range' 1 40).reverse, flag := true, inv := by decide : Foo }

/-! Test for a nested inductive -/

inductive Tree (α : Type) where
  | node : List (Tree α) → Bool → Tree α
  | leaf : α → Tree α
deriving Hashable

/-- info: 18299533346889728271 -/
#guard_msgs in
#eval hash <|
  Tree.node ((List.range' 1 10).reverse |>.map fun i => Tree.node [Tree.leaf i] (i % 2 == 0)) true

/-! Test for a mutual inductive -/

namespace Foo
mutual
inductive Tree (α : Type u) where
  | node : TreeList α → Tree α
  | leaf : α → Tree α
deriving Hashable

inductive TreeList (α : Type u) where
  | nil : TreeList α
  | cons : Tree α → TreeList α → TreeList α
deriving Hashable
end

/-- info: 6693367456468911342 -/
#guard_msgs in
#eval hash <| Tree.node (TreeList.cons (Tree.leaf 30)
  (TreeList.cons (Tree.leaf 20) (TreeList.cons (Tree.leaf 10) TreeList.nil)))

end Foo

/-!
One-field structures (or equivalently, one constructor inductives with only one relevant field)
just use the hash from the parent.
-/

inductive StructureLikeInductive where
  | field (n : Nat) (hn : n > 10) : StructureLikeInductive
deriving Hashable

example : hash (StructureLikeInductive.field x h) = hash x := rfl

structure A where
  b : Nat
deriving Hashable

example : hash (A.mk b) = hash b := rfl

/-!
Structures just get their hash from mixing the hashes of the children
without adding an additional `mixHash` for the constructor index
-/

structure SimpleStruct where
  a : Nat
  b : Nat
deriving Hashable

example (x : SimpleStruct) : hash x = mixHash (hash x.a) (hash x.b) := rfl

/-! Inductives get an additional `mixHash` for the constructor index -/

inductive MaybeSimpleStruct where
  | none
  | some (a b : Nat)
deriving Hashable

example (a b : Nat) : hash (MaybeSimpleStruct.some a b) = mixHash (mixHash 1 (hash a)) (hash b) :=
  rfl
