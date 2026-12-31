module

/-!
Regression test for `grind` exhausting its instance budget on nested folds (related to #16223).
Only folds over appends should trigger `foldl_append` and `foldr_append`.
-/

variable {α β : Type} (f : β → α → β) (g : α → β → β) (b : β)

section
variable (P Q R : Nat → Prop) (hP : ∀ k, 0 < k → P k) (hQ : ∀ k, P k → Q k) (hR : ∀ k, Q k → R k)
include hP hQ hR

example (a : Nat) (xs ys zs : List α)
    (_ : zs.foldl f (ys.foldl f (xs.foldl f b)) = xs.foldr g (ys.foldr g (zs.foldr g b))) :
    R (a + 1) := by
  grind (instances := 6)

example (a : Nat) (xs ys zs : Array α)
    (_ : zs.foldl f (ys.foldl f (xs.foldl f b)) = xs.foldr g (ys.foldr g (zs.foldr g b))) :
    R (a + 1) := by
  grind (instances := 6)

example (a : Nat) (xs ys zs : Vector α n)
    (_ : zs.foldl f (ys.foldl f (xs.foldl f b)) = xs.foldr g (ys.foldr g (zs.foldr g b))) :
    R (a + 1) := by
  grind (instances := 6)

end

example (xs ys : List α) :
    (xs ++ ys).foldl f b = ys.foldl f (xs.foldl f b) ∧
    (xs ++ ys).foldr g b = xs.foldr g (ys.foldr g b) := by grind

example (xs ys : Array α) :
    (xs ++ ys).foldl f b = ys.foldl f (xs.foldl f b) ∧
    (xs ++ ys).foldr g b = xs.foldr g (ys.foldr g b) := by grind

example (xs : Vector α n) (ys : Vector α m) :
    (xs ++ ys).foldl f b = ys.foldl f (xs.foldl f b) ∧
    (xs ++ ys).foldr g b = xs.foldr g (ys.foldr g b) := by grind
