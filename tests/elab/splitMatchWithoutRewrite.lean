/-!
`split` must still split a `match` whose cases it cannot rewrite with the match equations, e.g.
because the `match` is the argument of a function whose result type depends on it (here the
structure projection `PT.operation`). The split still makes progress: it substitutes the
discriminant and adds the hypotheses of the case. This pattern occurs in
`Init.Data.Iterators.Lemmas.Combinators.Monadic.FilterMap`.
-/

structure PT (α : Type) where
  Property : α → Prop
  operation : Option (Subtype Property)

def PT.pure (a : α) : PT α := ⟨fun _ => True, some ⟨a, trivial⟩⟩

def rhs (x : Option Nat) (g : Nat → PT Nat) : Option Nat :=
  x.elim (some 0) fun b => Option.map Subtype.val (g b).operation

example (x : Option Nat) (g : Nat → PT Nat) :
    Option.map Subtype.val (match x with | none => PT.pure 0 | some b => g b).operation =
      rhs x g := by
  split
  · guard_target =ₛ
      Option.map Subtype.val (match none with | none => PT.pure 0 | some b => g b).operation =
        rhs none g
    rfl
  · rfl
