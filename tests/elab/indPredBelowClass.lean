/-!
Recursive `class inductive` predicates get `below` and `brecOn` and support structural recursion.
-/

class inductive C : Nat → Prop where
  | z : C 0
  | s : C n → C (n+1)

/--
info: C.brecOn {motive : (a : Nat) → C a → Prop} {a✝ : Nat} (t : C a✝) (F_1 : ∀ (a : Nat) (t : C a), C.below t → motive a t) :
  motive a✝ t
-/
#guard_msgs in
#check C.brecOn

theorem C.t : C n → True
  | .z => trivial
  | .s h => C.t h
termination_by structural h => h

class inductive D (α : Type u) : Prop where
  | z : D α
  | s : α → D α → D α

theorem D.t {α : Type u} : D α → True
  | .z => trivial
  | .s _ h => D.t h
termination_by structural h => h
