/-!
# Names of inferred instances clash (issue 951)
-/

inductive ThingA where
| mkA
deriving Ord
instance : LE ThingA where
  LE a b := (compare a b).isLE

instance (t₁ t₂ : ThingA) : Decidable (t₁ <= t₂) := inferInstance
#check instDecidableLEThingA

inductive ThingB where
| mkB
deriving Ord
instance : LE ThingB where
  LE a b := (compare a b).isLE
instance (t₁ t₂ : ThingB) : Decidable (t₁ <= t₂) := inferInstance
#check instDecidableLEThingB
