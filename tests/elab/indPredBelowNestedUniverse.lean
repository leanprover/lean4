/-!
Structural recursion over a nested inductive predicate whose container has different universe
parameters than the predicate itself.
-/

inductive Box.{v} (α : Sort v) : Prop
  | mk : α → Box α

inductive P : Prop where
  | base : P
  | node : Box P → P

theorem P.t : P → True
  | .base => trivial
  | .node ⟨h⟩ => P.t h
termination_by structural h => h

/-! The predicate has a universe parameter of its own. -/

inductive Q (α : Type u) : Prop where
  | base : Q α
  | node : α → Box (Q α) → Q α

theorem Q.t {α : Type u} : Q α → True
  | .base => trivial
  | .node _ ⟨h⟩ => Q.t h
termination_by structural h => h

/-! A container with two universe parameters. -/

inductive Pair.{v, w} (α : Sort v) (β : Sort w) : Prop
  | mk : α → β → Pair α β

inductive R : Prop where
  | base : R
  | node : Pair R R → R

theorem R.t : R → True
  | .base => trivial
  | .node ⟨h, _⟩ => R.t h
termination_by structural h => h

/-! Matching on the container without destructuring it in the same pattern. -/

theorem R.t' : R → True
  | .base => trivial
  | .node p => match p with
    | ⟨_, h⟩ => R.t' h
termination_by structural h => h
