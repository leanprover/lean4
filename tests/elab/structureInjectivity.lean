module

/-!
Check the generated injection and simp theorems for independent fields, proof fields,
dependent fields and fields shared by the result indices.
-/

public structure Triple (α : Type u) where
  a : α
  b : Nat
  c : Bool := true

example (a a' : α) (b b' : Nat) (c c' : Bool) :
    (Triple.mk a b c = Triple.mk a' b' c') = (a = a' ∧ b = b' ∧ c = c') :=
  Triple.mk.injEq a b c a' b' c'

example (a a' : α) (b b' : Nat) (h : Triple.mk a b true = Triple.mk a' b' true) :
    a = a' ∧ b = b' ∧ true = true :=
  Triple.mk.inj h

example (a a' : α) (b : Nat) : Triple.mk a b true = Triple.mk a' b true ↔ a = a' := by simp

structure Box (α : Sort u) where
  val : α

example (x y : α) : (Box.mk x = Box.mk y) = (x = y) := Box.mk.injEq x y

structure WithProof where
  a : Nat
  h : a < 10
  b : Bool

example (h : a < 10) (h' : a' < 10) (b b' : Bool) :
    (WithProof.mk a h b = WithProof.mk a' h' b') = (a = a' ∧ b = b') :=
  WithProof.mk.injEq a h b a' h' b'

structure Dep where
  n : Nat
  i : Fin n

example (n m : Nat) (i : Fin n) (j : Fin m) :
    (Dep.mk n i = Dep.mk m j) = (n = m ∧ HEq i j) := Dep.mk.injEq n i m j

inductive AtIndex : Nat → Type where
  | mk (x : Nat) (n : Nat) (y : Fin n) : AtIndex n

example (x x' n : Nat) (y y' : Fin n) :
    (AtIndex.mk x n y = AtIndex.mk x' n y') = (x = x' ∧ y = y') :=
  AtIndex.mk.injEq x n y x' y'

inductive Optional where
  | mk (x : Nat) (y : Nat := x)

example (a b c d : Nat) :
    (Optional.mk a b = Optional.mk c d) = (a = c ∧ b = d) :=
  Optional.mk.injEq a b c d

inductive Mixed where
  | empty
  | single (x : Nat)
  | pair (x : Nat) (y : Bool)

example (h : Mixed.pair x y = Mixed.pair a b) : x = a ∧ y = b :=
  Mixed.pair.noConfusion h fun hx hy => ⟨hx, hy⟩

example (h : Mixed.single x = Mixed.pair a b) : False := Mixed.noConfusion h

example (h : WithProof.mk a p b = WithProof.mk a' p' b') : a = a' ∧ b = b' :=
  WithProof.mk.noConfusion h fun ha hb => ⟨ha, hb⟩

public inductive Vec (α : Type u) : Nat → Type u where
  | nil : Vec α 0
  | cons {n : Nat} (a : α) (as : Vec α n) : Vec α (n+1)

example (a b : α) (as bs : Vec α n) :
    (Vec.cons a as = Vec.cons b bs) = (a = b ∧ as = bs) := by simp

public inductive Rose (α : Type u) where
  | private node (a : α) (cs : List (Rose α))

example (a b : α) (cs ds : List (Rose α)) (h : Rose.node a cs = Rose.node b ds) :
    a = b ∧ cs = ds := Rose.node.inj h
