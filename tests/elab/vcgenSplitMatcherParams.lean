import Std.WP

/-!
One `vcgen` call splits applications of the same matcher at different parameters and universe levels.
-/

open Std.WP

set_option experimental.vcgen true

abbrev M := Except String

def isNone {α : Type u} (o : Option α) : M Bool :=
  match o with
  | some _ => pure false
  | none => pure true

-- The matcher parameter `α` is `List Nat`, then `Nat`.
example (a : Option (List Nat)) (b : Option Nat) :
    ⦃ True ⦄ (do let _ ← isNone a; isNone b) ⦃ fun r => r = b.isNone ⦄ := by
  vcgen [isNone] with finish

-- The matcher parameter `α` is `Type`, then `Nat`, at different universe levels.
example (a : Option Type) (b : Option Nat) :
    ⦃ True ⦄ (do let _ ← isNone a; isNone b) ⦃ fun r => r = b.isNone ⦄ := by
  vcgen [isNone] with finish

def isZero {n : Nat} (i : Fin n) : M Bool :=
  match i with
  | ⟨0, _⟩ => pure true
  | ⟨_ + 1, _⟩ => pure false

-- The type of the discriminant depends on the matcher parameter `n`.
example (a : Fin n) (b : Fin m) :
    ⦃ True ⦄ (do let _ ← isZero a; isZero b) ⦃ fun _ => True ⦄ := by
  vcgen [isZero] with finish

@[reducible] def getD {α : Type u} (o : Option α) (p q : Prop) : Prop :=
  match o with
  | some _ => p
  | none => q

-- Two splits of a postcondition.
example (p q : Prop) (a : Option (List Nat)) (b : Option Nat) (hp : p) (hq : q) :
    ⦃ True ⦄ (pure 1 : M Nat) ⦃ fun _ => getD a p q ∧ getD b p q ⦄ := by
  vcgen with finish
