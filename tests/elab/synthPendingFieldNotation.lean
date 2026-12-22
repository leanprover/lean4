/-!
Field notation on a term whose type is blocked by a pending instance, e.g.
`CategoryStruct.toQuiver.Hom F F` where the `CategoryStruct` instance is not synthesized yet.
Regression introduced by #17372.
-/

universe v u v₂ u₂
namespace CategoryTheory

class Quiver (V : Type u) where
  Hom : V → V → Sort v

infixr:10 " ⟶ " => Quiver.Hom

class CategoryStruct (obj : Type u) : Type max u (v + 1) extends Quiver.{v + 1} obj where
  id : ∀ X : obj, Hom X X
  comp : ∀ {X Y Z : obj}, (X ⟶ Y) → (Y ⟶ Z) → (X ⟶ Z)

notation "𝟙" => CategoryStruct.id
infixr:80 " ≫ " => CategoryStruct.comp

class Category (obj : Type u) : Type max u (v + 1) extends CategoryStruct.{v} obj where

structure Functor (C : Type u) [Category.{v} C] (D : Type u₂) [Category.{v₂} D] where
  obj : C → D
  map : ∀ {X Y : C}, (X ⟶ Y) → ((obj X) ⟶ (obj Y))

infixr:26 " ⥤ " => Functor

variable {C : Type u} [Category.{v} C] {D : Type u₂} [Category.{v₂} D]

structure NatTrans (F G : C ⥤ D) where
  app : ∀ X : C, F.obj X ⟶ G.obj X
  naturality : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), F.map f ≫ app Y = F.map f ≫ app Y

protected def NatTrans.id (F : C ⥤ D) : NatTrans F F where
  app X := 𝟙 (F.obj X)
  naturality _ _ _ := rfl

instance Functor.category : Category.{max u v₂} (C ⥤ D) where
  Hom F G := NatTrans F G
  id F := NatTrans.id F
  comp α β := ⟨fun X => α.app X ≫ β.app X, fun _ _ _ => rfl⟩

def Functor.id (C : Type u) [Category.{v} C] : C ⥤ C where
  obj X := X
  map f := f

notation "𝟭" => Functor.id

example := (𝟙 (𝟭 C) : _ ⟶ _).naturality
example := (𝟙 (𝟭 C) : _).naturality
example := (𝟙 (𝟭 C) : 𝟭 C ⟶ _).naturality
example := (show _ ⟶ _ from 𝟙 (𝟭 C)).naturality
example := (id (𝟙 (𝟭 C))).naturality
example := (𝟙 (𝟭 C)).naturality
example := (𝟙 (𝟭 C)).2
