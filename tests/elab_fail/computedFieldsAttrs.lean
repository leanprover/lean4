/-!
Computed fields reject compiler attributes that would expose their implementation to inlining or
specialization before `cases` on the inductive is lowered to its implementation type (#16926).
-/

inductive A where
  | a
  | b (n : Nat)
with
  @[computed_field, macro_inline] f : A → Nat
    | .a => 0
    | .b n => n

inductive B where
  | a
  | b (n : Nat)
with
  @[computed_field, specialize] f : B → Nat
    | .a => 0
    | .b n => n
